"
I define and manage VM-native multiple-dispatch generic selectors installed directly on Pharo `Behavior`s (`GenericDispatchVM`).

Callers send standard Smalltalk SistaV1 messages (`a collideWith: b`, `self render: s on: c`) with zero wrapper object at call sites. Each generic selector installs a generated stub `CompiledMethod` (`<llvmGeneratedGenericStub>` in protocol `'generic-dispatch-generated'`) on `ownerClass` with:
- `<primitive: 'primitiveMultiDispatch' module: 'GenericDispatchVM' error: __gdEc>` in literal 1 (0-based literal 0), and
- the canonical 11-slot Spur64 descriptor `Array` (`magic = 16r47445631`) in literal 2 (0-based literal 1).

Features:
- `#symmetric` (Julia/Cecil dominance, signaling `LLVMAmbiguousMethodError` on incomparable ties) and `#clos` (left-to-right lexicographic) specificity policies;
- Strict C1 receiver/`methodClass` compatibility validation across rule registration, fallbacks, pragmas, `callNextMethodWithArguments:`, and native leaf inlining;
- O(1) DFS preorder subclass interval table (`preorderTable`, `WordArray` indexed by 22-bit Spur64 `classIndex`) lazily/cooperatively refreshed on `ClassAdded`, `ClassModifiedClassDefinition`, and `ClassRemoved`;
- O(1) `Trait` bitset tables (`traitTables`, `ByteArray` bitsets covering all transitive trait users and their subclasses, with `traitComposition` slow-path fallback for unmapped classes);
- Composable VM-evaluable shape/value predicates (`LLVMDispatchPredicate`);
- Stateless lexical-home `callNextMethod` (`primitiveCallNextMethod` 3-arg `(desc, homeMethod, argsArray)`) chaining from most specific to least specific;
- Live Tier-3 LLVM 23 ORC native decision-tree compilation (`LLVMGenericDecisionTreeCompiler` + `LLVMOrcEngine` ABI v4);
- Pre-existing method preservation/restoration on `define:` / `undefine:on:` and automatic detachment on user hand-edits or `MethodModified` / `MethodRemoved`;
- Graceful pure-Smalltalk fallback resolver when running on a stock VM without `GenericDispatchVM`.
"
Class {
	#name : 'LLVMGenericDispatch',
	#superclass : 'Object',
	#instVars : [
		'selector',
		'ownerClass',
		'arity',
		'policy',
		'epoch',
		'rules',
		'traitList',
		'traitTables',
		'fallbackMethod',
		'dispatcherId',
		'descriptor',
		'stubMethod',
		'previousMethod',
		'previousProtocol',
		'disposed',
		'registeredTargets',
		'asyncCompileProcess',
		'compiledIR',
		'compiledSymbolName',
		'compiledEpoch',
		'compiledAotEpoch',
		'orcUnit',
		'engine'
	],
	#classVars : [
		'ExtraBehaviors',
		'FallbackStats',
		'FreedDispatcherIds',
		'HierarchyDirty',
		'HooksInstalled',
		'NextDispatcherId',
		'NextSymbolSequence',
		'OriginMethodMap',
		'Registry',
		'RegistryLock',
		'SharedClassByIndex',
		'SharedPreorderIntervals',
		'SharedPreorderTable',
		'TargetMethodSet',
		'TargetToEntryMap'
	],
	#category : 'LLVM-Orc',
	#package : 'LLVM-Orc'
}

{ #category : 'private - registry' }
LLVMGenericDispatch class >> allActiveTargetMethods [
	"Answer all CompiledMethods currently referenced as rule targetMethods or fallbackMethods across active generic descriptors in O(targets)."

	^ self lock critical: [ self targetMethodSet asArray ]
]

{ #category : 'querying' }
LLVMGenericDispatch class >> allEntries [

	| list |
	list := OrderedCollection new.
	self lock critical: [
		self registry valuesDo: [ :bySel |
			bySel valuesDo: [ :entry | list add: entry ] ] ].
	^ list asArray
]

{ #category : 'private - hierarchy' }
LLVMGenericDispatch class >> behavior: aBehavior includesOrInheritsTrait: aTrait [
	"Slow-path trait membership check walking aBehavior and its superclass chain via traitComposition / includesTrait:."

	| cur |
	(aBehavior notNil and: [ aBehavior isBehavior ]) ifFalse: [ ^ false ].
	aTrait ifNil: [ ^ false ].
	cur := aBehavior.
	[ cur notNil ] whileTrue: [
		((cur respondsTo: #includesTrait:) and: [
			 ([ cur includesTrait: aTrait ] on: Error do: [ false ]) ]) ifTrue: [
			^ true ].
		(self behavior: cur directlyUsesTrait: aTrait) ifTrue: [ ^ true ].
		cur := cur superclass ].
	^ false
]

{ #category : 'private - hierarchy' }
LLVMGenericDispatch class >> behavior: aBehavior directlyUsesTrait: aTrait [

	aBehavior isBehavior ifFalse: [ ^ false ].
	(aBehavior respondsTo: #traitComposition) ifFalse: [ ^ false ].
	^ [
	  | comp traits |
	  comp := aBehavior traitComposition.
	  traits := (comp notNil and: [ comp respondsTo: #allTraits ])
		            ifTrue: [ comp allTraits ]
		            ifFalse: [ #(  ) ].
	  traits anySatisfy: [ :t | t == aTrait ] ]
		  on: Error
		  do: [ false ]
]

{ #category : 'private - hierarchy' }
LLVMGenericDispatch class >> behavior: aBehavior usesAnyTraitIn: aTraitSet [

	aBehavior isBehavior ifFalse: [ ^ false ].
	(aBehavior respondsTo: #traitComposition) ifFalse: [ ^ false ].
	^ [
	  | comp traits |
	  comp := aBehavior traitComposition.
	  traits := (comp notNil and: [ comp respondsTo: #allTraits ])
		            ifTrue: [ comp allTraits ]
		            ifFalse: [ #(  ) ].
	  traits anySatisfy: [ :t | aTraitSet includes: t ] ]
		  on: Error
		  do: [ false ]
]

{ #category : 'private - hierarchy' }
LLVMGenericDispatch class >> buildClassIndexMapOnly [
	"Populate SharedClassByIndex via a single flat O(N) pass without sorting, DFS, or descriptor rebuilds (used by read-only classForClassIndex: queries such as X-Ray picSiteRows)."

	| classByIdx sfCls registerBeh |
	classByIdx := Dictionary new: 8192.
	registerBeh := [ :beh |
		| ci |
		ci := self classTagForClass: beh.
		ci > 0 ifTrue: [ classByIdx at: ci put: beh ] ].
	ProtoObject withAllSubclassesDo: [ :cls |
		registerBeh value: cls.
		cls classSide ifNotNil: [ :meta | registerBeh value: meta ] ].
	self extraBehaviors do: [ :beh |
		| cur |
		cur := beh.
		[ cur notNil ] whileTrue: [
			registerBeh value: cur.
			cur := cur superclass ] ].
	classByIdx at: 1 put: SmallInteger.
	classByIdx at: 2 put: Character.
	sfCls := Smalltalk globals at: #SmallFloat64 ifAbsent: [ nil ].
	sfCls ifNotNil: [ classByIdx at: 4 put: sfCls ].
	SharedClassByIndex := classByIdx
]

{ #category : 'private - hierarchy' }
LLVMGenericDispatch class >> buildPreorderHierarchyTables [
	"Perform a deterministic DFS walk over Pharo's class and metaclass hierarchy (including any anonymous Behaviors registered in generic rules) and build SharedPreorderTable (WordArray indexed by ci + 1), SharedPreorderIntervals (Behavior -> {start. span}), and SharedClassByIndex (ci -> Behavior)."

	| allBehaviors childrenMap roots visited intervals classByIdx maxCi counter visit wordLen preTable sfCls |
	allBehaviors := IdentitySet new: 16384.
	ProtoObject withAllSubclassesDo: [ :cls |
		allBehaviors add: cls.
		cls classSide ifNotNil: [ :meta | allBehaviors add: meta ] ].
	Smalltalk globals allClassesDo: [ :cls |
		allBehaviors add: cls.
		cls classSide ifNotNil: [ :meta | allBehaviors add: meta ] ].
	self extraBehaviors do: [ :beh |
		| cur |
		cur := beh.
		[ cur notNil ] whileTrue: [
			allBehaviors add: cur.
			cur := cur superclass ] ].

	childrenMap := IdentityDictionary new: allBehaviors size.
	roots := OrderedCollection new.
	allBehaviors do: [ :beh |
		| sup |
		sup := beh superclass.
		(sup isNil or: [ (allBehaviors includes: sup) not ])
			ifTrue: [ roots add: beh ]
			ifFalse: [
				(childrenMap at: sup ifAbsentPut: [ OrderedCollection new ]) add: beh ] ].

	roots := roots sorted: [ :a :b | (self sortNameForBehavior: a) <= (self sortNameForBehavior: b) ].
	visited := IdentitySet new: allBehaviors size.
	intervals := IdentityDictionary new: allBehaviors size.
	classByIdx := Dictionary new: allBehaviors size.
	maxCi := 8.
	counter := 0.

	visit := nil.
	visit := [ :beh |
		(visited includes: beh) ifFalse: [
			| start kids span ci |
			visited add: beh.
			counter := counter + 1.
			start := counter.
			kids := childrenMap at: beh ifAbsent: [ nil ].
			kids ifNotNil: [
				(kids sorted: [ :a :b |
					 (self sortNameForBehavior: a) <= (self sortNameForBehavior: b) ])
					do: [ :child | visit value: child ] ].
			span := counter - start.
			intervals at: beh put: { start. span }.
			ci := self classTagForClass: beh.
			ci > 0 ifTrue: [
				classByIdx at: ci put: beh.
				ci > maxCi ifTrue: [ maxCi := ci ] ] ] ].

	roots do: [ :root | visit value: root ].

	classByIdx at: 1 put: SmallInteger.
	classByIdx at: 2 put: Character.
	sfCls := Smalltalk globals at: #SmallFloat64 ifAbsent: [ nil ].
	sfCls ifNotNil: [ classByIdx at: 4 put: sfCls ].

	wordLen := maxCi + 2.
	wordLen odd ifTrue: [ wordLen := wordLen + 1 ].
	preTable := WordArray new: wordLen.
	intervals keysAndValuesDo: [ :beh :pair |
		| ci |
		ci := self classTagForClass: beh.
		(ci > 0 and: [ ci + 1 <= wordLen ]) ifTrue: [
			preTable at: ci + 1 put: pair first ] ].

	SharedPreorderTable := preTable.
	SharedPreorderIntervals := intervals.
	SharedClassByIndex := classByIdx
]

{ #category : 'private - hierarchy' }
LLVMGenericDispatch class >> buildTraitBitsetFor: aTrait [

	^ self buildTraitBitsetFor: aTrait minMaxClassIndex: 0
]

{ #category : 'private - hierarchy' }
LLVMGenericDispatch class >> buildTraitBitsetFor: aTrait minMaxClassIndex: minMaxCiInteger [
	"Build an O(1) Spur64 classIndex ByteArray bitset covering all direct/transitive users of aTrait and all their subclasses, sized to at least `minMaxCiInteger` so all mapped classes stay in-bounds."

	| seenTraits workTraits matchingBehaviors maxCi bitset |
	seenTraits := IdentitySet new.
	workTraits := OrderedCollection with: aTrait.
	matchingBehaviors := IdentitySet new.

	[ workTraits isNotEmpty ] whileTrue: [
		| curTrait users |
		curTrait := workTraits removeFirst.
		(seenTraits includes: curTrait) ifFalse: [
			seenTraits add: curTrait.
			users := (curTrait respondsTo: #users)
				         ifTrue: [ curTrait users ]
				         ifFalse: [ #(  ) ].
			users do: [ :u |
				(self isTraitObject: u)
					ifTrue: [ workTraits add: u ]
					ifFalse: [
						u isBehavior ifTrue: [
							u withAllSubclassesDo: [ :sub | matchingBehaviors add: sub ] ] ] ] ] ].

	self extraBehaviors do: [ :beh |
		((matchingBehaviors includes: beh) not and: [
			 (self behavior: beh usesAnyTraitIn: seenTraits) or: [
				 matchingBehaviors anySatisfy: [ :m | beh inheritsFrom: m ] ] ])
			ifTrue: [ matchingBehaviors add: beh ] ].

	maxCi := minMaxCiInteger max: 0.
	matchingBehaviors do: [ :beh |
		| ci |
		ci := self classTagForClass: beh.
		ci > maxCi ifTrue: [ maxCi := ci ] ].

	bitset := ByteArray new: (maxCi bitShift: -3) + 1.
	matchingBehaviors do: [ :beh |
		| ci byteIdx mask |
		ci := self classTagForClass: beh.
		ci > 0 ifTrue: [
			byteIdx := (ci bitShift: -3) + 1.
			mask := 1 bitShift: (ci bitAnd: 7).
			bitset at: byteIdx put: ((bitset at: byteIdx) bitOr: mask) ] ].
	^ bitset
]

{ #category : 'next-method' }
LLVMGenericDispatch class >> callNextMethod [
	"Stateless lexical-home next-method invocation: locates the enclosing generic rule from `thisContext sender homeMethod`, extracts its lexical receiver and arguments, and invokes the 3-arg `primitiveCallNextMethod` (or pure-Smalltalk fallback)."

	^ self
		  invokeCallNextMethodFromContext: thisContext sender
		  overrideArguments: nil
]

{ #category : 'next-method' }
LLVMGenericDispatch class >> callNextMethodWithArguments: anAllArgsArray [
	"Stateless lexical-home next-method invocation with explicit replacement arguments Array of size `arity` (`{ receiver. arg1. ... }`), validating C1 receiver/methodClass compatibility."

	^ self
		  invokeCallNextMethodFromContext: thisContext sender
		  overrideArguments: anAllArgsArray
]

{ #category : 'class index lookup' }
LLVMGenericDispatch class >> classForClassIndex: aClassIndex [
	"Read-only Spur64 classIndex -> Behavior lookup. Never triggers a DFS preorder rebuild or clears SharedPreorderTable on unknown indices."

	(aClassIndex isInteger and: [ aClassIndex > 0 ]) ifFalse: [ ^ nil ].
	aClassIndex = 1 ifTrue: [ ^ SmallInteger ].
	aClassIndex = 2 ifTrue: [ ^ Character ].
	aClassIndex = 4 ifTrue: [ ^ Smalltalk globals at: #SmallFloat64 ifAbsent: [ Float ] ].
	^ self lock critical: [
		  SharedClassByIndex ifNil: [ self buildClassIndexMapOnly ].
		  SharedClassByIndex at: aClassIndex ifAbsent: [ nil ] ]
]

{ #category : 'class index lookup' }
LLVMGenericDispatch class >> classNameForClassIndex: aClassIndex [

	| cls |
	(aClassIndex isInteger and: [ aClassIndex > 0 ]) ifFalse: [ ^ nil ].
	cls := self classForClassIndex: aClassIndex.
	cls ifNil: [ ^ 'Class#' , aClassIndex asString ].
	^ (cls name ifNil: [ cls printString ]) asString
]

{ #category : 'class index lookup' }
LLVMGenericDispatch class >> classTagForClass: aBehavior [
	"Answer the exact 22-bit Spur64 classIndex for aBehavior (primitive 175 enters aBehavior into the Spur class table if needed)."

	| sfCls |
	aBehavior == SmallInteger ifTrue: [ ^ 1 ].
	aBehavior == Character ifTrue: [ ^ 2 ].
	sfCls := Smalltalk globals at: #SmallFloat64 ifAbsent: [ nil ].
	(sfCls notNil and: [ aBehavior == sfCls ]) ifTrue: [ ^ 4 ].
	^ aBehavior basicIdentityHash bitAnd: 16r3FFFFF
]

{ #category : 'private - authoring' }
LLVMGenericDispatch class >> collectMethodsFromClassOrPackage: aClassOrPackage [

	| methods pkg org |
	methods := OrderedCollection new.
	aClassOrPackage isBehavior ifTrue: [
		{ aClassOrPackage instanceSide. aClassOrPackage classSide } asSet do: [ :beh |
			beh localMethods do: [ :m |
				(self isCompiledMethodObject: m) ifTrue: [ methods add: m ] ] ].
		^ methods ].
	(aClassOrPackage isString or: [ aClassOrPackage isSymbol ])
		ifTrue: [
			org := (Smalltalk globals
				        at: #PackageOrganizer
				        ifAbsent: [ Smalltalk globals at: #RPackageOrganizer ifAbsent: [ nil ] ])
				       ifNotNil: [ :cls | cls default ].
			org ifNil: [
				LLVMGenericDispatchError signal: 'No PackageOrganizer available' ].
			pkg := org
				       packageNamed: aClassOrPackage asString
				       ifAbsent: [
					       org
						       packageNamed: aClassOrPackage asSymbol
						       ifAbsent: [
							       LLVMGenericDispatchError signal:
								       'Package not found: ' , aClassOrPackage asString ] ].
			pkg methods do: [ :m |
				(self isCompiledMethodObject: m) ifTrue: [ methods add: m ] ].
			^ methods ]
		ifFalse: [
			(aClassOrPackage respondsTo: #methods) ifTrue: [
				aClassOrPackage methods do: [ :m |
					(self isCompiledMethodObject: m) ifTrue: [ methods add: m ] ].
				^ methods ] ].
	LLVMGenericDispatchError signal:
		'Expected a Behavior or Package in registerPragmasIn:, got '
		, aClassOrPackage printString
]

{ #category : 'compiling - orc' }
LLVMGenericDispatch class >> compileNativeDispatcherAsyncFor: aSelector on: anOwnerClass [

	^ self
		  compileNativeDispatcherAsyncFor: aSelector
		  on: anOwnerClass
		  optLevel: 2
]

{ #category : 'compiling - orc' }
LLVMGenericDispatch class >> compileNativeDispatcherAsyncFor: aSelector on: anOwnerClass optLevel: optLevel [

	| entry |
	entry := self entryFor: aSelector on: anOwnerClass ifAbsent: [
		         LLVMGenericDispatchError signal:
			         'No generic method defined for '
			         , (LLVMGenericDispatchError formatOwner: anOwnerClass selector: aSelector) ].
	^ entry compileNativeDispatcherOptLevel: optLevel async: true
]

{ #category : 'compiling - orc' }
LLVMGenericDispatch class >> compileNativeDispatcherFor: aSelector on: anOwnerClass [

	^ self
		  compileNativeDispatcherFor: aSelector
		  on: anOwnerClass
		  optLevel: 2
]

{ #category : 'compiling - orc' }
LLVMGenericDispatch class >> compileNativeDispatcherFor: aSelector on: anOwnerClass optLevel: optLevel [

	| entry |
	entry := self entryFor: aSelector on: anOwnerClass ifAbsent: [
		         LLVMGenericDispatchError signal:
			         'No generic method defined for '
			         , (LLVMGenericDispatchError formatOwner: anOwnerClass selector: aSelector) ].
	^ entry compileNativeDispatcherOptLevel: optLevel async: false
]

{ #category : 'private - authoring' }
LLVMGenericDispatch class >> compileStandaloneSource: sourceString onClass: targetBehavior expectedNumArgs: expectedNumArgs [

	| compiler cm |
	cm := [
	      compiler := targetBehavior compiler.
	      compiler source: sourceString.
	      (compiler respondsTo: #logged:) ifTrue: [ compiler logged: false ].
	      compiler compile ]
		      on: Error
		      do: [ :ex |
			      LLVMGenericDispatchError signal:
				      'Failed to compile generic target method on '
				      , targetBehavior printString , ': ' , ex messageText ].
	cm numArgs = expectedNumArgs ifFalse: [
		LLVMGenericDispatchError signal:
			'Compiled generic target method numArgs (' , cm numArgs asString
			, ') does not match generic selector numArgs (' , expectedNumArgs asString , ')' ].
	cm methodClass ifNil: [
		[ cm propertyAt: #llvmCompiledOnClass put: targetBehavior ]
			on: Error
			do: [ :ignore | ] ].
	^ cm
]

{ #category : 'authoring' }
LLVMGenericDispatch class >> define: aSelector on: anOwnerClass [

	^ self define: aSelector on: anOwnerClass policy: #symmetric
]

{ #category : 'authoring' }
LLVMGenericDispatch class >> define: aSelector on: anOwnerClass policy: aPolicySymbol [

	| sel normPolicy installedNew entry |
	(anOwnerClass isBehavior and: [ (self isTraitObject: anOwnerClass) not ]) ifFalse: [
		LLVMGenericDispatchError signal:
			'Generic ownerClass must be a Class/Behavior (not a Trait), got ' , anOwnerClass printString ].
	sel := aSelector asSymbol.
	normPolicy := self normalizePolicy: aPolicySymbol.
	self installSystemHooks.
	installedNew := false.
	entry := self lock critical: [
		         | bySel existing |
		         self ensureHierarchyUpToDateLocked.
		         self registerExtraBehavior: anOwnerClass.
		         bySel := self registry at: anOwnerClass ifAbsentPut: [ Dictionary new ].
		         existing := bySel at: sel ifAbsent: [ nil ].
		         existing
			         ifNil: [
				         installedNew := true.
				         existing := self new
					                     initializeSelector: sel
					                     ownerClass: anOwnerClass
					                     policy: normPolicy;
					                     yourself.
				         bySel at: sel put: existing.
				         existing ]
			         ifNotNil: [
				         existing policy: normPolicy.
				         existing ] ].
	installedNew ifTrue: [ self flushCache ].
	^ entry
]

{ #category : 'private - authoring' }
LLVMGenericDispatch class >> defineIfNeeded: aSelector on: anOwnerClass [

	| existing |
	existing := self entryFor: aSelector on: anOwnerClass ifAbsent: [ nil ].
	^ existing ifNil: [ self define: aSelector on: anOwnerClass ]
]

{ #category : 'private - devirtualization' }
LLVMGenericDispatch class >> descriptor: descArray hasPredicatedRuleOverlappingSite: picSite [
	"Answer true if any rule in descArray has a non-nil predicateSpec AND its type constraints can match the guarded (rcvrClassIdx, arg0ClassIdx, [arg1ClassIdx]) tuple."

	| arity rulesArr preTbl traitTbls siteTags |
	arity := descArray at: 2.
	rulesArr := descArray at: 5.
	preTbl := descArray at: 6.
	traitTbls := descArray at: 7.
	siteTags := Array new: arity withAll: 0.
	arity >= 1 ifTrue: [ siteTags at: 1 put: picSite rcvrClassIdx ].
	arity >= 2 ifTrue: [ siteTags at: 2 put: picSite arg0ClassIdx ].
	arity >= 3 ifTrue: [ siteTags at: 3 put: picSite arg1ClassIdx ].

	^ rulesArr anySatisfy: [ :rule |
		  (rule at: 5) notNil and: [
			  self
				  rule: rule
				  typeConstraintsCanMatchClassTags: siteTags
				  arity: arity
				  preorderTable: preTbl
				  traitTables: traitTbls ] ]
]

{ #category : 'querying' }
LLVMGenericDispatch class >> descriptorFor: aSelector on: anOwnerClass [

	| entry |
	entry := self entryFor: aSelector on: anOwnerClass ifAbsent: [ ^ nil ].
	^ entry descriptor
]

{ #category : 'querying' }
LLVMGenericDispatch class >> descriptorForStub: aCompiledMethod [

	(self isGenericStub: aCompiledMethod) ifFalse: [ ^ nil ].
	self ensureHierarchyUpToDate.
	^ aCompiledMethod literalAt: 2
]

{ #category : 'constants' }
LLVMGenericDispatch class >> descriptorMagic [
	"ASCII 'GDV1' = 16r47445631."

	^ 16r47445631
]

{ #category : 'private - registry' }
LLVMGenericDispatch class >> detachEntryLocked: anEntry preserveCurrentOwnerMethod: preserveBoolean [
	"Remove anEntry from Registry while holding self lock, disposing native ORC resources and registered targets without overwriting a hand-edited user method on ownerClass."

	| bySel |
	bySel := self registry at: anEntry ownerClass ifAbsent: [ nil ].
	bySel ifNotNil: [
		(bySel at: anEntry selector ifAbsent: [ nil ]) == anEntry ifTrue: [
			bySel removeKey: anEntry selector ifAbsent: [ ] ].
		bySel isEmpty ifTrue: [
			self registry removeKey: anEntry ownerClass ifAbsent: [ ] ] ].
	anEntry disposeLockedPreserveCurrentOwnerMethod: preserveBoolean
]

{ #category : 'private - hierarchy' }
LLVMGenericDispatch class >> ensureHierarchyUpToDate [

	(HierarchyDirty ~~ true and: [ SharedPreorderTable notNil ]) ifTrue: [ ^ self ].
	self lock critical: [ self ensureHierarchyUpToDateLocked ]
]

{ #category : 'private - hierarchy' }
LLVMGenericDispatch class >> ensureHierarchyUpToDateLocked [

	| entries |
	(HierarchyDirty == true or: [ SharedPreorderTable isNil ]) ifFalse: [ ^ self ].
	self buildPreorderHierarchyTables.
	HierarchyDirty := false.
	self registry isEmpty ifTrue: [ ^ self ].
	entries := OrderedCollection new.
	self registry valuesDo: [ :bySel |
		bySel valuesDo: [ :entry | entries add: entry ] ].
	entries do: [ :entry | entry refreshFromCleanHierarchyLocked ]
]

{ #category : 'private - hierarchy' }
LLVMGenericDispatch class >> ensurePreorderHierarchyTables [

	SharedPreorderTable ifNil: [ self buildPreorderHierarchyTables ].
	HierarchyDirty := false
]

{ #category : 'querying' }
LLVMGenericDispatch class >> entryFor: aSelector on: anOwnerClass [

	^ self entryFor: aSelector on: anOwnerClass ifAbsent: [ nil ]
]

{ #category : 'querying' }
LLVMGenericDispatch class >> entryFor: aSelector on: anOwnerClass ifAbsent: aBlock [

	| entry |
	entry := self lock critical: [
		         self ensureHierarchyUpToDateLocked.
		         (self registry at: anOwnerClass ifAbsent: [ nil ])
			         ifNil: [ nil ]
			         ifNotNil: [ :bySel | bySel at: aSelector asSymbol ifAbsent: [ nil ] ] ].
	^ entry ifNil: aBlock
]

{ #category : 'querying' }
LLVMGenericDispatch class >> entryForDescriptor: aDescriptorArray [

	(self isValidDescriptor: aDescriptorArray) ifFalse: [ ^ nil ].
	^ self
		  entryFor: (aDescriptorArray at: 8)
		  on: (aDescriptorArray at: 9)
		  ifAbsent: [ nil ]
]

{ #category : 'querying' }
LLVMGenericDispatch class >> entryForStub: aCompiledMethod [

	| desc |
	desc := self descriptorForStub: aCompiledMethod.
	desc ifNil: [ ^ nil ].
	^ self entryForDescriptor: desc
]

{ #category : 'querying' }
LLVMGenericDispatch class >> entryForTargetMethod: aCompiledMethod [
	"O(1) lookup from a registered target or fallback CompiledMethod to its owning LLVMGenericDispatch entry."

	(self isCompiledMethodObject: aCompiledMethod) ifFalse: [ ^ nil ].
	^ self lock critical: [
		  self ensureHierarchyUpToDateLocked.
		  self targetToEntryMap at: aCompiledMethod ifAbsent: [ nil ] ]
]

{ #category : 'private - hierarchy' }
LLVMGenericDispatch class >> extraBehaviors [

	^ ExtraBehaviors ifNil: [ ExtraBehaviors := WeakIdentitySet new ]
]

{ #category : 'private - fallback' }
LLVMGenericDispatch class >> fallbackCallNextMethodDescriptor: descArray homeMethod: aHomeMethod matchArguments: matchArgs execArguments: execArgs errorCode: ec [
	"Stateless lexical-home next-method fallback using (descArray, aHomeMethod, matchArgs, execArgs). Matches C primitiveCallNextMethod semantics byte-for-byte."

	| sel owner chain idx nextMethod |
	sel := (self isValidDescriptor: descArray)
		       ifTrue: [ descArray at: 8 ]
		       ifFalse: [ nil ].
	owner := (self isValidDescriptor: descArray)
		         ifTrue: [ descArray at: 9 ]
		         ifFalse: [ nil ].
	ec == 104 ifTrue: [
		^ LLVMNoNextMethodError
			  signalForSelector: sel
			  ownerClass: owner
			  arguments: execArgs ].
	ec == 102 ifTrue: [
		^ LLVMAmbiguousMethodError
			  signalForSelector: sel
			  ownerClass: owner
			  arguments: execArgs ].
	(ec == 103 or: [ ec == #'bad argument' ]) ifTrue: [
		^ LLVMGenericDispatchError
			  signalForSelector: sel
			  ownerClass: owner
			  arguments: execArgs
			  errorCode: 103
			  message: 'Invalid callNextMethod invocation or incompatible replacement receiver' ].

	(self isValidDescriptor: descArray) ifFalse: [
		^ LLVMGenericDispatchError
			  signalForSelector: sel
			  ownerClass: owner
			  arguments: execArgs
			  errorCode: 103
			  message: 'Invalid generic descriptor in callNextMethod' ].
	((thisContext objectClass: execArgs) == Array and: [
		 execArgs size = (descArray at: 2) ]) ifFalse: [
		^ LLVMGenericDispatchError
			  signalForSelector: sel
			  ownerClass: owner
			  arguments: execArgs
			  errorCode: 103
			  message: 'Invalid replacement arguments Array in callNextMethodWithArguments:' ].

	self ensureHierarchyUpToDate.
	((descArray at: 5) anySatisfy: [ :r | (r at: 6) == aHomeMethod ]) ifFalse: [
		^ LLVMNoNextMethodError
			  signalForSelector: sel
			  ownerClass: owner
			  arguments: execArgs ].

	chain := self
		         resolveOrderedMethodsOrAmbiguousForDescriptor: descArray
		         arguments: matchArgs.
	chain == #ambiguous ifTrue: [
		^ LLVMAmbiguousMethodError
			  signalForSelector: sel
			  ownerClass: owner
			  arguments: execArgs ].

	idx := chain identityIndexOf: aHomeMethod.
	idx = 0 ifTrue: [
		^ LLVMNoNextMethodError
			  signalForSelector: sel
			  ownerClass: owner
			  arguments: execArgs ].

	idx < chain size
		ifTrue: [
			nextMethod := chain at: idx + 1.
			nextMethod == #ambiguous ifTrue: [
				^ LLVMAmbiguousMethodError
					  signalForSelector: sel
					  ownerClass: owner
					  arguments: execArgs ] ]
		ifFalse: [
			nextMethod := descArray at: 10.
			(nextMethod notNil and: [ nextMethod ~~ aHomeMethod ]) ifFalse: [
				^ LLVMNoNextMethodError
					  signalForSelector: sel
					  ownerClass: owner
					  arguments: execArgs ] ].

	self
		validateRuntimeReceiver: execArgs first
		forTargetMethod: nextMethod
		selector: sel
		ownerClass: owner
		arguments: execArgs.
	^ nextMethod
		  valueWithReceiver: execArgs first
		  arguments: execArgs allButFirst
]

{ #category : 'runtime fallback' }
LLVMGenericDispatch class >> fallbackForDescriptor: aDescriptorArray errorCode: ec receiver: aReceiver arguments: anArgsArray [
	"Invoked by the compiled generic stub body when primitiveMultiDispatch fails with an error code (101, 102, 103) or when running on a stock VM without GenericDispatchVM."

	| allArgs sel owner chain firstMethod |
	allArgs := ({ aReceiver } , anArgsArray) asArray.
	aDescriptorArray == #__llvmGenericDispatchDescPlaceholder__ ifTrue: [
		^ LLVMGenericDispatchError
			  signalForSelector: nil
			  ownerClass: (thisContext objectClass: aReceiver)
			  arguments: allArgs
			  errorCode: 103
			  message: 'Unbound <llvmGeneratedGenericStub> placeholder (re-run LLVMGenericDispatch registerPragmasIn:)' ].
	(self isValidDescriptor: aDescriptorArray) ifFalse: [
		^ LLVMGenericDispatchError
			  signalForSelector: nil
			  ownerClass: (thisContext objectClass: aReceiver)
			  arguments: allArgs
			  errorCode: 103
			  message: 'Invalid generic dispatch descriptor (expected 11-slot GDV1 Array)' ].
	sel := aDescriptorArray at: 8.
	owner := aDescriptorArray at: 9.
	ec == 101 ifTrue: [
		^ LLVMNoApplicableMethodError
			  signalForSelector: sel
			  ownerClass: owner
			  arguments: allArgs ].
	ec == 102 ifTrue: [
		^ LLVMAmbiguousMethodError
			  signalForSelector: sel
			  ownerClass: owner
			  arguments: allArgs ].
	ec == 103 ifTrue: [
		^ LLVMGenericDispatchError
			  signalForSelector: sel
			  ownerClass: owner
			  arguments: allArgs
			  errorCode: 103
			  message: 'Generic dispatch arity, descriptor, or receiver methodClass mismatch for '
				  , (LLVMGenericDispatchError formatOwner: owner selector: sel) ].

	allArgs size = (aDescriptorArray at: 2) ifFalse: [
		^ LLVMGenericDispatchError
			  signalForSelector: sel
			  ownerClass: owner
			  arguments: allArgs
			  errorCode: 103
			  message: 'Generic dispatch arity mismatch' ].

	self ensureHierarchyUpToDate.
	self incrementFallbackStatAt: 3.
	chain := self resolveOrderedMethodsOrAmbiguousForDescriptor: aDescriptorArray arguments: allArgs.
	chain == #ambiguous ifTrue: [
		self incrementFallbackStatAt: 6.
		^ LLVMAmbiguousMethodError
			  signalForSelector: sel
			  ownerClass: owner
			  arguments: allArgs ].
	chain isEmpty ifTrue: [
		| fb |
		fb := aDescriptorArray at: 10.
		(fb notNil and: [ self isCompiledMethodObject: fb ]) ifTrue: [
			self
				validateRuntimeReceiver: aReceiver
				forTargetMethod: fb
				selector: sel
				ownerClass: owner
				arguments: allArgs.
			^ fb valueWithReceiver: aReceiver arguments: anArgsArray ].
		self incrementFallbackStatAt: 7.
		^ LLVMNoApplicableMethodError
			  signalForSelector: sel
			  ownerClass: owner
			  arguments: allArgs ].

	firstMethod := chain first.
	self
		validateRuntimeReceiver: aReceiver
		forTargetMethod: firstMethod
		selector: sel
		ownerClass: owner
		arguments: allArgs.
	^ firstMethod valueWithReceiver: aReceiver arguments: anArgsArray
]

{ #category : 'private - fallback' }
LLVMGenericDispatch class >> fallbackStats [

	^ FallbackStats ifNil: [ FallbackStats := Array new: 9 withAll: 0 ]
]

{ #category : 'caching' }
LLVMGenericDispatch class >> flushCache [
	"Flush the VM generic dispatch cache + method cache (via GenericDispatchVM when present, or Object flushCache on a stock VM) and record local flush. Answers true if GenericDispatchVM flushed, false on stock VM."

	| vmRes |
	self incrementFallbackStatAt: 9.
	vmRes := self primitiveGenericFlushCache.
	vmRes == true ifTrue: [ ^ true ].
	Object flushCache.
	^ false
]

{ #category : 'authoring' }
LLVMGenericDispatch class >> for: aSelector on: anOwnerClass fallback: aCompiledMethodOrNil [

	| entry |
	entry := self defineIfNeeded: aSelector on: anOwnerClass.
	entry fallbackMethod: aCompiledMethodOrNil.
	^ entry
]

{ #category : 'authoring' }
LLVMGenericDispatch class >> for: aSelector on: anOwnerClass fallbackCompile: aSourceString [

	| entry cm |
	entry := self defineIfNeeded: aSelector on: anOwnerClass.
	cm := self
		      compileStandaloneSource: aSourceString
		      onClass: anOwnerClass
		      expectedNumArgs: aSelector asSymbol numArgs.
	entry fallbackMethod: cm.
	^ entry
]

{ #category : 'authoring' }
LLVMGenericDispatch class >> for: aSelector on: anOwnerClass when: typesArray compile: sourceString [

	^ self
		  for: aSelector
		  on: anOwnerClass
		  when: typesArray
		  where: nil
		  exact: false
		  compile: sourceString
]

{ #category : 'authoring' }
LLVMGenericDispatch class >> for: aSelector on: anOwnerClass when: typesArray method: aCompiledMethod [

	^ self
		  for: aSelector
		  on: anOwnerClass
		  when: typesArray
		  where: nil
		  exact: false
		  method: aCompiledMethod
]

{ #category : 'authoring' }
LLVMGenericDispatch class >> for: aSelector on: anOwnerClass when: typesArray where: aPredicate compile: sourceString [

	^ self
		  for: aSelector
		  on: anOwnerClass
		  when: typesArray
		  where: aPredicate
		  exact: false
		  compile: sourceString
]

{ #category : 'authoring' }
LLVMGenericDispatch class >> for: aSelector on: anOwnerClass when: typesArray where: aPredicate exact: exactBoolOrArray compile: sourceString [

	| targetClass cm |
	targetClass := self receiverCompilationClassForTypes: typesArray ownerClass: anOwnerClass.
	cm := self
		      compileStandaloneSource: sourceString
		      onClass: targetClass
		      expectedNumArgs: aSelector asSymbol numArgs.
	^ self
		  for: aSelector
		  on: anOwnerClass
		  when: typesArray
		  where: aPredicate
		  exact: exactBoolOrArray
		  method: cm
]

{ #category : 'authoring' }
LLVMGenericDispatch class >> for: aSelector on: anOwnerClass when: typesArray where: aPredicate exact: exactBoolOrArray method: aCompiledMethod [

	| entry |
	entry := self defineIfNeeded: aSelector on: anOwnerClass.
	entry
		addRuleForTypes: typesArray
		predicate: aPredicate
		exact: exactBoolOrArray
		method: aCompiledMethod.
	^ entry
]

{ #category : 'authoring' }
LLVMGenericDispatch class >> for: aSelector on: anOwnerClass when: typesArray where: aPredicate method: aCompiledMethod [

	^ self
		  for: aSelector
		  on: anOwnerClass
		  when: typesArray
		  where: aPredicate
		  exact: false
		  method: aCompiledMethod
]

{ #category : 'authoring' }
LLVMGenericDispatch class >> for: aSelector on: anOwnerClass whenExact: typesArray compile: sourceString [

	^ self
		  for: aSelector
		  on: anOwnerClass
		  when: typesArray
		  where: nil
		  exact: true
		  compile: sourceString
]

{ #category : 'authoring' }
LLVMGenericDispatch class >> for: aSelector on: anOwnerClass whenExact: typesArray method: aCompiledMethod [

	^ self
		  for: aSelector
		  on: anOwnerClass
		  when: typesArray
		  where: nil
		  exact: true
		  method: aCompiledMethod
]

{ #category : 'authoring' }
LLVMGenericDispatch class >> for: aSelector on: anOwnerClass whenExact: typesArray where: aPredicate compile: sourceString [

	^ self
		  for: aSelector
		  on: anOwnerClass
		  when: typesArray
		  where: aPredicate
		  exact: true
		  compile: sourceString
]

{ #category : 'authoring' }
LLVMGenericDispatch class >> for: aSelector on: anOwnerClass whenExact: typesArray where: aPredicate method: aCompiledMethod [

	^ self
		  for: aSelector
		  on: anOwnerClass
		  when: typesArray
		  where: aPredicate
		  exact: true
		  method: aCompiledMethod
]

{ #category : 'private - registry' }
LLVMGenericDispatch class >> freeDispatcherId: anIdInteger [

	(anIdInteger isInteger and: [ anIdInteger between: 1 and: 65535 ]) ifFalse: [ ^ self ].
	self lock critical: [
		FreedDispatcherIds ifNil: [ FreedDispatcherIds := OrderedCollection new ].
		(FreedDispatcherIds includes: anIdInteger) ifFalse: [
			FreedDispatcherIds addLast: anIdInteger ] ]
]

{ #category : 'constants' }
LLVMGenericDispatch class >> generatedStubPragmaSelector [

	^ #llvmGeneratedGenericStub
]

{ #category : 'constants' }
LLVMGenericDispatch class >> generatedStubProtocol [

	^ #'generic-dispatch-generated'
]

{ #category : 'private - hierarchy' }
LLVMGenericDispatch class >> hierarchySnapshotLocked [
	"Return one atomic { SharedPreorderTable. SharedPreorderIntervals } pair while holding self lock."

	self ensurePreorderHierarchyTables.
	^ { SharedPreorderTable. SharedPreorderIntervals }
]

{ #category : 'private - fallback' }
LLVMGenericDispatch class >> incrementFallbackStatAt: oneBasedIndex [

	self lock critical: [
		| arr |
		arr := self fallbackStats.
		arr at: oneBasedIndex put: (arr at: oneBasedIndex) + 1 ]
]

{ #category : 'class initialization' }
LLVMGenericDispatch class >> initialize [

	SessionManager default registerSystemClassNamed: self name
]

{ #category : 'system hooks' }
LLVMGenericDispatch class >> installSystemHooks [

	| announcer target |
	HooksInstalled == true ifTrue: [ ^ self ].
	announcer := SystemAnnouncer uniqueInstance.
	announcer unsubscribe: self.
	target := (announcer respondsTo: #weak)
		          ifTrue: [ announcer weak ]
		          ifFalse: [ announcer ].
	#( #ClassAdded #ClassModifiedClassDefinition #ClassRemoved ) do: [ :sym |
		Smalltalk globals
			at: sym
			ifPresent: [ :cls | target when: cls send: #onHierarchyChanged: to: self ] ].
	#( #MethodModified #MethodRemoved ) do: [ :sym |
		Smalltalk globals
			at: sym
			ifPresent: [ :cls | target when: cls send: #onMethodChanged: to: self ] ].
	HooksInstalled := true
]

{ #category : 'private - fallback' }
LLVMGenericDispatch class >> invokeCallNextMethodFromContext: senderCtx overrideArguments: overrideArgsOrNil [

	| homeMethod entry desc arity homeCtx matchArgs execArgs nargs |
	senderCtx ifNil: [ ^ LLVMNoNextMethodError signalNoNextMethod ].
	homeMethod := [ senderCtx homeMethod ]
		              on: Error
		              do: [ senderCtx method ].
	entry := self entryForTargetMethod: homeMethod.
	entry ifNil: [ ^ LLVMNoNextMethodError signalNoNextMethod ].
	desc := entry descriptor.
	homeMethod == entry fallbackMethod ifTrue: [
		^ LLVMNoNextMethodError
			  signalForSelector: (desc at: 8)
			  ownerClass: (desc at: 9)
			  arguments: overrideArgsOrNil ].
	arity := desc at: 2.

	homeCtx := senderCtx home ifNil: [
		           senderCtx findContextSuchThat: [ :c | c method == homeMethod ] ].
	homeCtx ifNotNil: [
		nargs := arity - 1.
		matchArgs := Array new: arity.
		matchArgs at: 1 put: homeCtx receiver.
		1 to: nargs do: [ :i | matchArgs at: i + 1 put: (homeCtx tempAt: i) ] ].

	overrideArgsOrNil
		ifNotNil: [ :ov |
			((thisContext objectClass: ov) == Array and: [ ov size = arity ]) ifFalse: [
				^ LLVMGenericDispatchError
					  signalForSelector: (desc at: 8)
					  ownerClass: (desc at: 9)
					  arguments: ov
					  errorCode: 103
					  message:
						  'callNextMethodWithArguments: expects an Array of size arity ('
						  , arity asString , ')' ].
			execArgs := ov.
			matchArgs ifNil: [ matchArgs := ov ] ]
		ifNil: [
			matchArgs ifNil: [
				^ LLVMGenericDispatchError
					  signalForSelector: (desc at: 8)
					  ownerClass: (desc at: 9)
					  arguments: nil
					  errorCode: 103
					  message: 'Unable to locate lexical home activation for callNextMethod' ].
			execArgs := matchArgs ].

	^ self
		  primitiveCallNextMethodDescriptor: desc
		  homeMethod: homeMethod
		  arguments: execArgs
		  matchArguments: matchArgs
]

{ #category : 'testing' }
LLVMGenericDispatch class >> isActiveTargetMethod: aCompiledMethod [
	"O(1) membership test for whether aCompiledMethod is an active generic rule target or fallback."

	(self isCompiledMethodObject: aCompiledMethod) ifFalse: [ ^ false ].
	^ self lock critical: [ self targetMethodSet includes: aCompiledMethod ]
]

{ #category : 'testing' }
LLVMGenericDispatch class >> isCompiledMethodObject: anObject [
	"Mirror-based check that anObject is a real CompiledMethod and NOT nil or a CompiledBlock."

	| cls cbCls |
	anObject == nil ifTrue: [ ^ false ].
	cls := thisContext objectClass: anObject.
	(cls == CompiledMethod or: [ cls inheritsFrom: CompiledMethod ]) ifFalse: [ ^ false ].
	cbCls := Smalltalk globals at: #CompiledBlock ifAbsent: [ nil ].
	(cbCls notNil and: [ cls == cbCls or: [ cls inheritsFrom: cbCls ] ]) ifTrue: [ ^ false ].
	^ true
]

{ #category : 'testing' }
LLVMGenericDispatch class >> isGeneratedStubMethod: aCompiledMethod [

	(self isCompiledMethodObject: aCompiledMethod) ifFalse: [ ^ false ].
	(self isGenericStub: aCompiledMethod) ifTrue: [ ^ true ].
	^ [ aCompiledMethod hasPragmaNamed: self generatedStubPragmaSelector ]
		  on: Error
		  do: [ false ]
]

{ #category : 'testing' }
LLVMGenericDispatch class >> isGenericStub: aCompiledMethod [

	| desc |
	(self isCompiledMethodObject: aCompiledMethod) ifFalse: [ ^ false ].
	aCompiledMethod numLiterals >= 2 ifFalse: [ ^ false ].
	desc := aCompiledMethod literalAt: 2.
	^ self isValidDescriptor: desc
]

{ #category : 'testing' }
LLVMGenericDispatch class >> isObject: anObject kindOf: aBehavior [
	"Proxy-safe mirror equivalent of `anObject isKindOf: aBehavior`."

	| cls |
	cls := thisContext objectClass: anObject.
	^ cls == aBehavior or: [ cls inheritsFrom: aBehavior ]
]

{ #category : 'private - devirtualization' }
LLVMGenericDispatch class >> isSafeForCallerDevirtualizationSite: picSite selector: selectorOrNil [
	"H3 & C1 defense-in-depth for caller-side speculative generic devirtualization:
	1. Locate the live LLVMGenericDispatch entry for (rcvrClassIdx, selectorOrNil / resolvedCalleeMethod);
	2. Refuse if no live entry exists, if policyFlags bit 1 (hasPredicates) is set, or if any predicated rule can overlap (rcvr, arg0, [arg1]);
	3. Refuse if resolvedCalleeMethod is a generic stub or its methodClass is incompatible with rcvrClassIdx."

	| rcvrCls callee entry stub desc |
	picSite ifNil: [ ^ false ].
	self ensureHierarchyUpToDate.
	rcvrCls := self classForClassIndex: picSite rcvrClassIdx.
	callee := picSite resolvedCalleeMethod.
	entry := nil.

	(selectorOrNil notNil and: [ rcvrCls notNil ]) ifTrue: [
		stub := [ rcvrCls lookupSelector: selectorOrNil ]
			        on: Error
			        do: [ nil ].
		stub ifNotNil: [ entry := self entryForStub: stub ] ].
	(entry isNil and: [ callee notNil ]) ifTrue: [
		entry := self entryForTargetMethod: callee ].
	(entry isNil and: [ selectorOrNil isNil and: [ callee isNil and: [ rcvrCls notNil ] ] ])
		ifTrue: [
			| cur matches |
			matches := IdentitySet new.
			cur := rcvrCls.
			self lock critical: [
				[ cur notNil ] whileTrue: [
					(self registry at: cur ifAbsent: [ nil ]) ifNotNil: [ :bySel |
						bySel valuesDo: [ :e |
							e arity = (1 + picSite nargs) ifTrue: [ matches add: e ] ] ].
					cur := cur superclass ] ].
			matches size = 1 ifTrue: [ entry := matches anyOne ] ].

	entry ifNil: [ ^ false ].
	desc := entry descriptor.
	(desc at: 2) = (1 + picSite nargs) ifFalse: [ ^ false ].
	"H3: Reject if policyFlags bit 1 (hasPredicates) is set OR any predicated rule overlaps site tags"
	(((desc at: 3) bitAnd: 2) ~= 0) ifTrue: [ ^ false ].
	(self descriptor: desc hasPredicatedRuleOverlappingSite: picSite) ifTrue: [ ^ false ].

	"C1 defense-in-depth on resolved callee"
	callee ifNotNil: [
		((self isCompiledMethodObject: callee) and: [
			 (self isGeneratedStubMethod: callee) not ]) ifFalse: [ ^ false ].
		(rcvrCls notNil and: [ callee methodClass notNil ]) ifTrue: [
			(self isTraitObject: callee methodClass)
				ifTrue: [
					(self behavior: rcvrCls includesOrInheritsTrait: callee methodClass) ifFalse: [
						^ false ] ]
				ifFalse: [
					(rcvrCls includesBehavior: callee methodClass) ifFalse: [ ^ false ] ] ] ].
	^ true
]

{ #category : 'testing' }
LLVMGenericDispatch class >> isTraitObject: anObject [

	anObject == nil ifTrue: [ ^ false ].
	^ (anObject respondsTo: #isTrait) and: [ anObject isTrait ]
]

{ #category : 'testing' }
LLVMGenericDispatch class >> isVMPrimitiveAvailable [

	^ self primitiveGenericDispatchStats isArray
]

{ #category : 'testing' }
LLVMGenericDispatch class >> isValidDescriptor: anObject [

	^ (thisContext objectClass: anObject) == Array
		  and: [ anObject size = 11
		  and: [ (anObject at: 1) == self descriptorMagic ] ]
]

{ #category : 'private - registry' }
LLVMGenericDispatch class >> lock [

	^ RegistryLock ifNil: [ RegistryLock := Monitor new ]
]

{ #category : 'private - resolution' }
LLVMGenericDispatch class >> matchingRulesForDescriptor: descArray arguments: allArgs [

	| rulesArr preTbl traitTbls arity argTags out |
	arity := descArray at: 2.
	rulesArr := descArray at: 5.
	preTbl := descArray at: 6.
	traitTbls := descArray at: 7.
	argTags := allArgs collect: [ :arg | self runtimeClassTagForObject: arg ].
	out := OrderedCollection new.
	rulesArr do: [ :rule |
		(self
			 rule: rule
			 matchesArguments: allArgs
			 tags: argTags
			 arity: arity
			 preorderTable: preTbl
			 traitTables: traitTbls) ifTrue: [ out add: rule ] ].
	^ out asArray
]

{ #category : 'private - validation' }
LLVMGenericDispatch class >> methodAccessesReceiverInstVars: aCompiledMethod [
	"Answer true if aCompiledMethod is a quick ivar getter (264..519) or decodes any SistaV1 receiver-ivar push/store bytecode."

	| prim start end bytes dec |
	prim := aCompiledMethod primitive.
	(prim between: 264 and: 519) ifTrue: [ ^ true ].
	start := aCompiledMethod initialPC.
	end := aCompiledMethod endPC.
	end < start ifTrue: [ ^ false ].
	bytes := ByteArray new: end - start + 1.
	start to: end do: [ :i | bytes at: i - start + 1 put: (aCompiledMethod at: i) ].
	dec := [ LLVMSistaDecoder decodeBytecodes: bytes ]
		       on: Error
		       do: [ ^ true ].
	^ dec instructions anySatisfy: [ :ins |
		  | op |
		  op := ins opcode.
		  (op between: 0 and: 15)
			  or: [ (op between: 200 and: 207)
			  or: [ op = 226 or: [ op = 240 or: [ op = 243 ] ] ] ] ]
]

{ #category : 'private - authoring' }
LLVMGenericDispatch class >> method: aCompiledMethod hasMultiMethodPragmaForSelector: genSelector owner: ownerBehavior [

	(self isCompiledMethodObject: aCompiledMethod) ifFalse: [ ^ false ].
	^ [
	  aCompiledMethod pragmas anySatisfy: [ :p |
		  (#( #multiMethod:on:types:
		      #multiMethod:on:types:exact:
		      #multiMethod:on:types:policy:
		      #multiMethod:on:types:exact:policy: ) includes: p selector) and: [
			  (p argumentAt: 1) asSymbol == genSelector and: [
				  ([ self normalizeTypeElement: (p argumentAt: 2) ]
					   on: Error
					   do: [ nil ]) == ownerBehavior ] ] ] ]
		  on: Error
		  do: [ false ]
]

{ #category : 'private - authoring' }
LLVMGenericDispatch class >> method: aCompiledMethod hasMultiMethodFallbackPragmaForSelector: genSelector owner: ownerBehavior [

	(self isCompiledMethodObject: aCompiledMethod) ifFalse: [ ^ false ].
	^ [
	  aCompiledMethod pragmas anySatisfy: [ :p |
		  p selector == #multiMethodFallback:on: and: [
			  (p argumentAt: 1) asSymbol == genSelector and: [
				  ([ self normalizeTypeElement: (p argumentAt: 2) ]
					   on: Error
					   do: [ nil ]) == ownerBehavior ] ] ] ]
		  on: Error
		  do: [ false ]
]

{ #category : 'private - registry' }
LLVMGenericDispatch class >> nextDispatcherId [

	^ self lock critical: [
		  (FreedDispatcherIds notNil and: [ FreedDispatcherIds isNotEmpty ])
			  ifTrue: [ FreedDispatcherIds removeFirst ]
			  ifFalse: [
				  NextDispatcherId ifNil: [ NextDispatcherId := 0 ].
				  NextDispatcherId >= 65535 ifTrue: [
					  LLVMGenericDispatchError signal: 'Exhausted 1..65535 generic dispatcher IDs' ].
				  NextDispatcherId := NextDispatcherId + 1.
				  NextDispatcherId ] ]
]

{ #category : 'private - registry' }
LLVMGenericDispatch class >> nextSymbolSequence [

	^ self lock critical: [
		  NextSymbolSequence := (NextSymbolSequence ifNil: [ 0 ]) + 1.
		  NextSymbolSequence ]
]

{ #category : 'private - authoring' }
LLVMGenericDispatch class >> normalizePolicy: aPolicySymbol [

	| sym |
	sym := (aPolicySymbol ifNil: [ #symmetric ]) asSymbol.
	(sym == #symmetric or: [ sym == #julia ]) ifTrue: [ ^ #symmetric ].
	(sym == #clos or: [ sym == #leftToRight ]) ifTrue: [ ^ #clos ].
	LLVMGenericDispatchError signal:
		'Unsupported generic dispatch policy ' , aPolicySymbol printString
		, ' (expected #symmetric or #clos)'
]

{ #category : 'private - authoring' }
LLVMGenericDispatch class >> normalizeTypeElement: anObject [

	(anObject isNil or: [ anObject == #* or: [ anObject == #any ] ]) ifTrue: [ ^ nil ].
	(anObject isBehavior or: [ self isTraitObject: anObject ]) ifTrue: [ ^ anObject ].
	anObject isSymbol ifTrue: [
		| str global |
		str := anObject asString.
		(str endsWith: ' class') ifTrue: [
			global := Smalltalk globals at: (str allButLast: 6) trimBoth asSymbol ifAbsent: [ nil ].
			(global notNil and: [ global isBehavior ]) ifTrue: [ ^ global classSide ] ].
		global := Smalltalk globals at: anObject ifAbsent: [ nil ].
		(global notNil and: [ global isBehavior or: [ self isTraitObject: global ] ]) ifTrue: [
			^ global ] ].
	LLVMGenericDispatchError signal:
		'Invalid generic dispatch type specializer ' , anObject printString
		, ' (expected Behavior, Trait, or nil wildcard)'
]

{ #category : 'class index lookup' }
LLVMGenericDispatch class >> objectClassOf: anObject [
	"Proxy-safe mirror class lookup (`Context >> #objectClass:`)."

	^ thisContext objectClass: anObject
]

{ #category : 'system hooks' }
LLVMGenericDispatch class >> onHierarchyChanged: anAnnouncement [
	"M4 lazy/dirty hierarchy invalidation: incrementally maintain SharedClassByIndex in O(1), mark preorder tables dirty, and flush/invalidate active descriptors ONLY on the clean->dirty transition so batch package loads execute in O(1) per class.
	Generics with trait rules are refreshed on every change: the VM decides the use of a trait only from the bitsets, so while the hierarchy is dirty it would miss new users and accept a class that got the recycled classIndex of a removed user."

	| shouldFlush |
	shouldFlush := false.
	self lock critical: [
		self updateClassByIndexFromHierarchyAnnouncementLocked: anAnnouncement.
		SharedPreorderTable := nil.
		SharedPreorderIntervals := nil.
		self registry isEmpty ifFalse: [
			| entries wasDirty |
			wasDirty := HierarchyDirty == true.
			HierarchyDirty := true.
			entries := OrderedCollection new.
			self registry valuesDo: [ :bySel |
				bySel valuesDo: [ :entry |
					(wasDirty not or: [ entry hasTraitRules ]) ifTrue: [
						entries add: entry ] ] ].
			entries do: [ :entry | entry markHierarchyDirtyLocked ].
			shouldFlush := entries isNotEmpty ] ].
	shouldFlush ifTrue: [ self flushCache ]
]

{ #category : 'system hooks' }
LLVMGenericDispatch class >> onMethodChanged: anAnnouncement [
	"H4 & M6: React to MethodModified and MethodRemoved announcements.
	- If a generic stub on ownerClass>>selector was hand-edited or removed by the user, detach the generic cleanly without overwriting the user's method;
	- If a registered rule target or fallback CompiledMethod was edited or removed, refresh or detach affected rules and invalidate ORC caches."

	| annClass removedCls modifiedCls oldMethod newMethod shouldFlush |
	anAnnouncement ifNil: [ ^ self ].
	shouldFlush := false.
	self lock critical: [
		self registry isEmpty ifTrue: [ ^ self ].
		annClass := thisContext objectClass: anAnnouncement.
		removedCls := Smalltalk globals at: #MethodRemoved ifAbsent: [ nil ].
		modifiedCls := Smalltalk globals at: #MethodModified ifAbsent: [ nil ].
		oldMethod := nil.
		newMethod := nil.
		annClass == removedCls
			ifTrue: [ oldMethod := anAnnouncement methodRemoved ]
			ifFalse: [
				annClass == modifiedCls
					ifTrue: [
						oldMethod := anAnnouncement oldMethod.
						newMethod := anAnnouncement newMethod ]
					ifFalse: [
						(anAnnouncement respondsTo: #oldMethod) ifTrue: [
							oldMethod := anAnnouncement oldMethod.
							newMethod := (anAnnouncement respondsTo: #newMethod)
								             ifTrue: [ anAnnouncement newMethod ]
								             ifFalse: [ nil ] ].
						(oldMethod isNil and: [ anAnnouncement respondsTo: #methodRemoved ]) ifTrue: [
							oldMethod := anAnnouncement methodRemoved ] ] ].
		oldMethod ifNil: [ ^ self ].

		(OrderedCollection streamContents: [ :s |
			 self registry valuesDo: [ :bySel |
				 bySel valuesDo: [ :e | s nextPut: e ] ] ]) do: [ :entry |
			(entry handleSystemMethodChangedFrom: oldMethod to: newMethod) ifTrue: [
				shouldFlush := true ] ] ].
	shouldFlush ifTrue: [ self flushCache ]
]

{ #category : 'private - registry' }
LLVMGenericDispatch class >> originMethodForTarget: aCompiledMethod [

	^ self originMethodMap at: aCompiledMethod ifAbsent: [ aCompiledMethod ]
]

{ #category : 'private - registry' }
LLVMGenericDispatch class >> originMethodMap [

	^ OriginMethodMap ifNil: [ OriginMethodMap := IdentityDictionary new ]
]

{ #category : 'private - resolution' }
LLVMGenericDispatch class >> positionRelationBetweenRule: ruleA andRule: ruleB at: posIndex descriptor: descArray [
	"Compare per-position specificity A[p] vs B[p] per Section 3 of the spec.
	Answers #moreSpecific (A < B), #equal (A == B), #lessSpecific (A > B), or #incomparable."

	| kindA kindB typeA typeB startA spanA startB spanB aSubB bSubA |
	kindA := (ruleA at: 2) at: posIndex.
	kindB := (ruleB at: 2) at: posIndex.
	kindA = 0 ifTrue: [ ^ kindB = 0 ifTrue: [ #equal ] ifFalse: [ #lessSpecific ] ].
	kindB = 0 ifTrue: [ ^ #moreSpecific ].

	(kindA = 3 and: [ kindB = 3 ]) ifTrue: [
		^ ((ruleA at: 1) at: posIndex) == ((ruleB at: 1) at: posIndex)
			  ifTrue: [ #equal ]
			  ifFalse: [ #incomparable ] ].
	(kindA <= 2 and: [ kindB = 3 ]) ifTrue: [ ^ #moreSpecific ].
	(kindA = 3 and: [ kindB <= 2 ]) ifTrue: [ ^ #lessSpecific ].

	typeA := (ruleA at: 1) at: posIndex.
	typeB := (ruleB at: 1) at: posIndex.
	typeA == typeB ifTrue: [
		kindA = kindB ifTrue: [ ^ #equal ].
		^ kindA = 1
			  ifTrue: [ #moreSpecific ]
			  ifFalse: [ #lessSpecific ] ].

	startA := (ruleA at: 3) at: posIndex.
	spanA := (ruleA at: 4) at: posIndex.
	startB := (ruleB at: 3) at: posIndex.
	spanB := (ruleB at: 4) at: posIndex.

	aSubB := (kindA = 2 and: [ kindB = 2 and: [ startA > 0 and: [ startB > 0 ] ] ])
		         ifTrue: [ startA >= startB and: [ startA + spanA <= (startB + spanB) ] ]
		         ifFalse: [ typeA inheritsFrom: typeB ].
	aSubB ifTrue: [
		^ kindB = 2
			  ifTrue: [ #moreSpecific ]
			  ifFalse: [ #incomparable ] ].

	bSubA := (kindA = 2 and: [ kindB = 2 and: [ startA > 0 and: [ startB > 0 ] ] ])
		         ifTrue: [ startB >= startA and: [ startB + spanB <= (startA + spanA) ] ]
		         ifFalse: [ typeB inheritsFrom: typeA ].
	bSubA ifTrue: [
		^ kindA = 2
			  ifTrue: [ #lessSpecific ]
			  ifFalse: [ #incomparable ] ].

	^ #incomparable
]

{ #category : 'private - hierarchy' }
LLVMGenericDispatch class >> preorderIntervalForBehavior: aBehavior [

	^ self lock critical: [
		  self registerExtraBehavior: aBehavior.
		  self ensurePreorderHierarchyTables.
		  SharedPreorderIntervals at: aBehavior ifAbsent: [ #( 0 0 ) ] ]
]

{ #category : 'private - hierarchy' }
LLVMGenericDispatch class >> preorderTable [

	^ self lock critical: [
		  self ensurePreorderHierarchyTables.
		  SharedPreorderTable ]
]

{ #category : 'private - registry' }
LLVMGenericDispatch class >> prepareUniqueTargetMethodLocked: aCompiledMethod forEntry: anEntry replacing: oldTargetOrNil [
	"Ensure every registered rule/fallback across all active generics owns a unique CompiledMethod object identity so TargetToEntryMap and stateless lexical-home callNextMethod resolve in O(1) without ambiguity."

	| originCm existingOwner |
	originCm := self originMethodForTarget: aCompiledMethod.
	aCompiledMethod == oldTargetOrNil ifTrue: [
		self originMethodMap at: aCompiledMethod put: originCm.
		^ aCompiledMethod ].
	existingOwner := self targetToEntryMap at: aCompiledMethod ifAbsent: [ nil ].
	(existingOwner isNil and: [ (anEntry referencesTargetMethod: aCompiledMethod) not ])
		ifTrue: [
			self originMethodMap at: aCompiledMethod put: originCm.
			^ aCompiledMethod ].
	^ aCompiledMethod copy
		  in: [ :cloned |
			  self originMethodMap at: cloned put: originCm.
			  cloned ]
]

{ #category : 'primitives' }
LLVMGenericDispatch class >> primitiveCallNextMethodDescriptor: descArray homeMethod: aHomeMethod arguments: anAllArgsArray [

	<primitive: 'primitiveCallNextMethod' module: 'GenericDispatchVM' error: ec>
	^ #__fallback__ -> ec
]

{ #category : 'private - fallback' }
LLVMGenericDispatch class >> primitiveCallNextMethodDescriptor: descArray homeMethod: aHomeMethod arguments: execArgs matchArguments: matchArgs [

	| res |
	res := self
		       primitiveCallNextMethodDescriptor: descArray
		       homeMethod: aHomeMethod
		       arguments: execArgs.
	((thisContext objectClass: res) == Association and: [ res key == #__fallback__ ])
		ifFalse: [ ^ res ].
	^ self
		  fallbackCallNextMethodDescriptor: descArray
		  homeMethod: aHomeMethod
		  matchArguments: matchArgs
		  execArguments: execArgs
		  errorCode: res value
]

{ #category : 'primitives' }
LLVMGenericDispatch class >> primitiveGenericDispatchStats [

	<primitive: 'primitiveGenericDispatchStats' module: 'GenericDispatchVM' error: ec>
	^ nil
]

{ #category : 'primitives' }
LLVMGenericDispatch class >> primitiveGenericFlushCache [

	<primitive: 'primitiveGenericFlushCache' module: 'GenericDispatchVM' error: ec>
	^ nil
]

{ #category : 'primitives' }
LLVMGenericDispatch class >> primitiveGenericResolveAllStub: aStubMethod arguments: anArgsArray [

	<primitive: 'primitiveGenericResolveAll' module: 'GenericDispatchVM' error: ec>
	ec == 102 ifTrue: [
		| desc |
		desc := (self isGenericStub: aStubMethod)
			        ifTrue: [ aStubMethod literalAt: 2 ]
			        ifFalse: [ nil ].
		^ LLVMAmbiguousMethodError
			  signalForSelector: (desc ifNotNil: [ desc at: 8 ])
			  ownerClass: (desc ifNotNil: [ desc at: 9 ])
			  arguments: anArgsArray ].
	ec == 103 ifTrue: [
		LLVMGenericDispatchError
			signalForSelector: ((self isCompiledMethodObject: aStubMethod)
					 ifTrue: [ aStubMethod selector ]
					 ifFalse: [ nil ])
			ownerClass: nil
			arguments: anArgsArray
			errorCode: 103
			message: 'Invalid stub or arity in primitiveGenericResolveAll' ].
	^ #__fallback__
]

{ #category : 'primitives' }
LLVMGenericDispatch class >> primitiveGenericResolveStub: aStubMethod arguments: anArgsArray [

	<primitive: 'primitiveGenericResolve' module: 'GenericDispatchVM' error: ec>
	ec == 102 ifTrue: [ ^ #ambiguous ].
	ec == 101 ifTrue: [ ^ nil ].
	ec == 103 ifTrue: [
		LLVMGenericDispatchError
			signalForSelector: ((self isCompiledMethodObject: aStubMethod)
					 ifTrue: [ aStubMethod selector ]
					 ifFalse: [ nil ])
			ownerClass: nil
			arguments: anArgsArray
			errorCode: 103
			message: 'Invalid stub or arity in primitiveGenericResolve' ].
	^ #__fallback__
]

{ #category : 'querying' }
LLVMGenericDispatch class >> rawStats [

	| arr |
	arr := self primitiveGenericDispatchStats.
	(arr isArray and: [ arr size >= 9 ]) ifTrue: [ ^ arr ].
	LLVMOrcEngine default isGenericDispatcherSupported ifTrue: [
		arr := [ LLVMOrcEngine default primitiveGenericDispatchStats ]
			       on: Error
			       do: [ nil ].
		(arr isArray and: [ arr size >= 9 ]) ifTrue: [ ^ arr ] ].
	^ self lock critical: [ self fallbackStats copy ]
]

{ #category : 'private - authoring' }
LLVMGenericDispatch class >> receiverCompilationClassForTypes: typesArray ownerClass: anOwnerClass [

	| firstType |
	(typesArray isCollection and: [ typesArray isNotEmpty ]) ifFalse: [ ^ anOwnerClass ].
	firstType := self normalizeTypeElement: typesArray first.
	^ (firstType notNil and: [
		   firstType isBehavior and: [ (self isTraitObject: firstType) not ] ])
		  ifTrue: [ firstType ]
		  ifFalse: [ anOwnerClass ]
]

{ #category : 'private - hierarchy' }
LLVMGenericDispatch class >> registerExtraBehavior: aBehavior [

	| needRebuild cur |
	(aBehavior isBehavior and: [ (self isTraitObject: aBehavior) not ]) ifFalse: [ ^ self ].
	needRebuild := false.
	cur := aBehavior.
	[ cur notNil ] whileTrue: [
		(self extraBehaviors includes: cur) ifFalse: [
			self extraBehaviors add: cur.
			SharedClassByIndex ifNotNil: [ :map |
				| ci |
				ci := self classTagForClass: cur.
				ci > 0 ifTrue: [ map at: ci put: cur ] ].
			(SharedPreorderIntervals notNil and: [
				 (SharedPreorderIntervals includesKey: cur) not ]) ifTrue: [
				needRebuild := true ] ].
		cur := cur superclass ].
	needRebuild ifTrue: [
		SharedPreorderTable := nil.
		SharedPreorderIntervals := nil ]
]

{ #category : 'authoring - pragmas' }
LLVMGenericDispatch class >> registerPragmasIn: aClassOrPackage [
	"Discover and register all <multiMethod: ...> and <multiMethodFallback: ...> methods in a Behavior, RPackage/Package, or package name String/Symbol. Answers the count of registered rules."

	| methods registeredCount |
	methods := self collectMethodsFromClassOrPackage: aClassOrPackage.
	registeredCount := 0.
	methods do: [ :cm |
		(self isGeneratedStubMethod: cm) ifFalse: [
			cm pragmas do: [ :pragma |
				(self registerSinglePragma: pragma onMethod: cm) ifTrue: [
					registeredCount := registeredCount + 1 ] ] ] ].
	^ registeredCount
]

{ #category : 'private - authoring' }
LLVMGenericDispatch class >> registerSinglePragma: aPragma onMethod: aCompiledMethod [

	| pSel genSel ownerRef owner types exact policy entry |
	pSel := aPragma selector.
	pSel == #multiMethodFallback:on: ifTrue: [
		genSel := (aPragma argumentAt: 1) asSymbol.
		ownerRef := self normalizeTypeElement: (aPragma argumentAt: 2).
		(ownerRef notNil and: [
			 ownerRef isBehavior and: [ (self isTraitObject: ownerRef) not ] ]) ifFalse: [
			LLVMGenericDispatchError signal: 'Invalid ownerClass in ' , aPragma printString ].
		self for: genSel on: ownerRef fallback: aCompiledMethod.
		^ true ].

	(#( #multiMethod:on:types:
	    #multiMethod:on:types:exact:
	    #multiMethod:on:types:policy:
	    #multiMethod:on:types:exact:policy: ) includes: pSel) ifFalse: [ ^ false ].

	genSel := (aPragma argumentAt: 1) asSymbol.
	owner := self normalizeTypeElement: (aPragma argumentAt: 2).
	(owner notNil and: [ owner isBehavior and: [ (self isTraitObject: owner) not ] ]) ifFalse: [
		LLVMGenericDispatchError signal: 'Invalid ownerClass in ' , aPragma printString ].
	types := aPragma argumentAt: 3.
	exact := false.
	policy := nil.
	pSel == #multiMethod:on:types:exact: ifTrue: [ exact := aPragma argumentAt: 4 ].
	pSel == #multiMethod:on:types:policy: ifTrue: [ policy := aPragma argumentAt: 4 ].
	pSel == #multiMethod:on:types:exact:policy: ifTrue: [
		exact := aPragma argumentAt: 4.
		policy := aPragma argumentAt: 5 ].

	entry := policy
		         ifNil: [ self defineIfNeeded: genSel on: owner ]
		         ifNotNil: [ self define: genSel on: owner policy: policy ].
	entry
		addRuleForTypes: types
		predicate: nil
		exact: exact
		method: aCompiledMethod.
	^ true
]

{ #category : 'private - registry' }
LLVMGenericDispatch class >> registry [

	^ Registry ifNil: [ Registry := IdentityDictionary new ]
]

{ #category : 'authoring' }
LLVMGenericDispatch class >> removeSignature: typesArray from: aSelector on: anOwnerClass [

	| entry |
	entry := self entryFor: aSelector on: anOwnerClass ifAbsent: [ ^ false ].
	^ entry removeSignature: typesArray
]

{ #category : 'private - resolution' }
LLVMGenericDispatch class >> resolveAllMethodsForDescriptor: descArray arguments: allArgs [
	"Pure Smalltalk resolution returning all applicable targetMethods ordered from most specific to least specific (including fallbackMethod only when zero rules match). Signals LLVMAmbiguousMethodError (ec = 102) if symmetric mode encounters incomparable ties."

	| matching policy remaining ordered |
	matching := self matchingRulesForDescriptor: descArray arguments: allArgs.
	matching isEmpty ifTrue: [
		| fb |
		fb := descArray at: 10.
		^ (fb notNil and: [ self isCompiledMethodObject: fb ])
			  ifTrue: [ { fb } ]
			  ifFalse: [ #(  ) ] ].
	policy := ((descArray at: 3) bitAnd: 1) ~= 0
		          ifTrue: [ #clos ]
		          ifFalse: [ #symmetric ].
	remaining := matching asOrderedCollection.
	ordered := OrderedCollection new: remaining size.
	[ remaining isNotEmpty ] whileTrue: [
		| layer |
		layer := remaining select: [ :cand |
			         remaining noneSatisfy: [ :other |
				         other ~~ cand and: [
					         self
						         rule: other
						         dominates: cand
						         inPolicy: policy
						         descriptor: descArray ] ] ].
		(policy == #symmetric and: [ layer size ~= 1 ]) ifTrue: [
			^ LLVMAmbiguousMethodError
				  signalForSelector: (descArray at: 8)
				  ownerClass: (descArray at: 9)
				  arguments: allArgs ].
		layer isEmpty ifTrue: [ layer := OrderedCollection with: remaining first ].
		layer do: [ :r |
			ordered add: (r at: 6).
			remaining remove: r ] ].
	^ ordered asArray
]

{ #category : 'querying' }
LLVMGenericDispatch class >> resolveAllStub: aStubMethod withArguments: anArgsArray [
	"Answer an Array of applicable CompiledMethods ordered from most specific to least specific, signaling LLVMAmbiguousMethodError (102) on symmetric ties."

	| vmRes desc |
	(self isGenericStub: aStubMethod) ifFalse: [
		LLVMGenericDispatchError
			signalForSelector: nil
			ownerClass: nil
			arguments: anArgsArray
			errorCode: 103
			message: 'Expected a generic stub CompiledMethod in resolveAllStub:withArguments:' ].
	self ensureHierarchyUpToDate.
	desc := aStubMethod literalAt: 2.
	((thisContext objectClass: anArgsArray) == Array and: [
		 anArgsArray size = (desc at: 2) ]) ifFalse: [
		LLVMGenericDispatchError
			signalForSelector: (desc at: 8)
			ownerClass: (desc at: 9)
			arguments: anArgsArray
			errorCode: 103
			message: 'Argument count does not match generic descriptor arity' ].
	vmRes := self primitiveGenericResolveAllStub: aStubMethod arguments: anArgsArray.
	vmRes ~~ #__fallback__ ifTrue: [ ^ vmRes ].
	^ self resolveAllMethodsForDescriptor: desc arguments: anArgsArray
]

{ #category : 'private - resolution' }
LLVMGenericDispatch class >> resolveOrderedMethodsOrAmbiguousForDescriptor: descArray arguments: allArgs [
	"Resolve applicable methods for execution. If the top maximal layer has >= 2 incomparable candidates, answers #ambiguous."

	| matching policy remaining ordered firstLayer |
	matching := self matchingRulesForDescriptor: descArray arguments: allArgs.
	matching isEmpty ifTrue: [ ^ #(  ) ].
	policy := ((descArray at: 3) bitAnd: 1) ~= 0
		          ifTrue: [ #clos ]
		          ifFalse: [ #symmetric ].
	remaining := matching asOrderedCollection.
	ordered := OrderedCollection new: remaining size.
	firstLayer := true.
	[ remaining isNotEmpty ] whileTrue: [
		| layer |
		layer := remaining select: [ :cand |
			         remaining noneSatisfy: [ :other |
				         other ~~ cand and: [
					         self
						         rule: other
						         dominates: cand
						         inPolicy: policy
						         descriptor: descArray ] ] ].
		layer size ~= 1 ifTrue: [
			firstLayer ifTrue: [ ^ #ambiguous ].
			ordered add: #ambiguous.
			^ ordered asArray ].
		ordered add: (layer first at: 6).
		remaining remove: layer first.
		firstLayer := false ].
	^ ordered asArray
]

{ #category : 'querying' }
LLVMGenericDispatch class >> resolveStub: aStubMethod withArguments: anArgsArray [
	"Answer the winning target CompiledMethod, #ambiguous (catching VM ec = 102 with zero heap scan), or nil (pure query without activation)."

	| vmRes desc chain fb |
	(self isGenericStub: aStubMethod) ifFalse: [
		LLVMGenericDispatchError
			signalForSelector: nil
			ownerClass: nil
			arguments: anArgsArray
			errorCode: 103
			message: 'Expected a generic stub CompiledMethod in resolveStub:withArguments:' ].
	self ensureHierarchyUpToDate.
	desc := aStubMethod literalAt: 2.
	((thisContext objectClass: anArgsArray) == Array and: [
		 anArgsArray size = (desc at: 2) ]) ifFalse: [
		LLVMGenericDispatchError
			signalForSelector: (desc at: 8)
			ownerClass: (desc at: 9)
			arguments: anArgsArray
			errorCode: 103
			message: 'Argument count does not match generic descriptor arity' ].
	vmRes := self primitiveGenericResolveStub: aStubMethod arguments: anArgsArray.
	vmRes ~~ #__fallback__ ifTrue: [ ^ vmRes ].
	chain := self resolveOrderedMethodsOrAmbiguousForDescriptor: desc arguments: anArgsArray.
	chain == #ambiguous ifTrue: [ ^ #ambiguous ].
	chain isNotEmpty ifTrue: [ ^ chain first ].
	fb := desc at: 10.
	^ (fb notNil and: [ self isCompiledMethodObject: fb ])
		  ifTrue: [ fb ]
		  ifFalse: [ nil ]
]

{ #category : 'private - resolution' }
LLVMGenericDispatch class >> rule: ruleArray dominates: otherRuleArray inPolicy: policySymbol descriptor: descArray [

	| arity strictlyBetter hintA hintB |
	ruleArray == otherRuleArray ifTrue: [ ^ false ].
	arity := descArray at: 2.
	hintA := ruleArray at: 7.
	hintB := otherRuleArray at: 7.

	policySymbol == #clos ifTrue: [
		1 to: arity do: [ :p |
			| rel |
			rel := self
				       positionRelationBetweenRule: ruleArray
				       andRule: otherRuleArray
				       at: p
				       descriptor: descArray.
			rel == #moreSpecific ifTrue: [ ^ true ].
			rel == #lessSpecific ifTrue: [ ^ false ].
			rel == #incomparable ifTrue: [ ^ false ] ].
		^ hintA > hintB ].

	strictlyBetter := false.
	1 to: arity do: [ :p |
		| rel |
		rel := self
			       positionRelationBetweenRule: ruleArray
			       andRule: otherRuleArray
			       at: p
			       descriptor: descArray.
		(rel == #lessSpecific or: [ rel == #incomparable ]) ifTrue: [ ^ false ].
		rel == #moreSpecific ifTrue: [ strictlyBetter := true ] ].
	^ strictlyBetter or: [ hintA > hintB ]
]

{ #category : 'private - resolution' }
LLVMGenericDispatch class >> rule: ruleArray matchesArguments: allArgs tags: argTags arity: arity preorderTable: preTbl traitTables: traitTbls [

	| kinds starts spans predSpec |
	kinds := ruleArray at: 2.
	starts := ruleArray at: 3.
	spans := ruleArray at: 4.
	1 to: arity do: [ :p |
		| kind ci |
		kind := kinds at: p.
		ci := argTags at: p.
		kind = 1 ifTrue: [
			ci = (starts at: p) ifFalse: [ ^ false ] ].
		kind = 2 ifTrue: [
			| start span pre matched |
			start := starts at: p.
			span := spans at: p.
			pre := (start > 0 and: [ preTbl notNil and: [ ci + 1 <= preTbl size ] ])
				       ifTrue: [ preTbl at: ci + 1 ]
				       ifFalse: [ 0 ].
			matched := pre > 0
				           ifTrue: [ pre >= start and: [ pre - start <= span ] ]
				           ifFalse: [
					           | rtCls targetCls |
					           rtCls := thisContext objectClass: (allArgs at: p).
					           targetCls := (ruleArray at: 1) at: p.
					           rtCls == targetCls or: [ rtCls inheritsFrom: targetCls ] ].
			matched ifFalse: [ ^ false ] ].
		kind = 3 ifTrue: [
			| traitId bitset byteIdx bitMask isMapped hasBit |
			traitId := starts at: p.
			bitset := (traitTbls notNil and: [ traitId between: 1 and: traitTbls size ])
				          ifTrue: [ traitTbls at: traitId ]
				          ifFalse: [ nil ].
			byteIdx := (ci bitShift: -3) + 1.
			bitMask := 1 bitShift: (ci bitAnd: 7).
			isMapped := preTbl notNil and: [
				            ci + 1 <= preTbl size and: [ (preTbl at: ci + 1) > 0 ] ].
			hasBit := (isMapped and: [ bitset notNil and: [ byteIdx <= bitset size ] ])
				          ifTrue: [ ((bitset at: byteIdx) bitAnd: bitMask) ~= 0 ]
				          ifFalse: [
					          self
						          behavior: (thisContext objectClass: (allArgs at: p))
						          includesOrInheritsTrait: ((ruleArray at: 1) at: p) ].
			hasBit ifFalse: [ ^ false ] ] ].
	predSpec := ruleArray at: 5.
	predSpec ifNil: [ ^ true ].
	^ LLVMDispatchPredicate evaluateSpec: predSpec withArguments: allArgs
]

{ #category : 'private - devirtualization' }
LLVMGenericDispatch class >> rule: ruleArray typeConstraintsCanMatchClassTags: siteTags arity: arity preorderTable: preTbl traitTables: traitTbls [

	| kinds starts spans |
	kinds := ruleArray at: 2.
	starts := ruleArray at: 3.
	spans := ruleArray at: 4.
	1 to: arity do: [ :p |
		| kind ci |
		kind := kinds at: p.
		ci := siteTags at: p.
		(kind ~= 0 and: [ ci > 0 ]) ifTrue: [
			kind = 1 ifTrue: [
				ci = (starts at: p) ifFalse: [ ^ false ] ].
			kind = 2 ifTrue: [
				| start span pre cls targetCls |
				start := starts at: p.
				span := spans at: p.
				pre := (start > 0 and: [ preTbl notNil and: [ ci + 1 <= preTbl size ] ])
					       ifTrue: [ preTbl at: ci + 1 ]
					       ifFalse: [ 0 ].
				pre > 0
					ifTrue: [ (pre >= start and: [ pre - start <= span ]) ifFalse: [ ^ false ] ]
					ifFalse: [
						cls := self classForClassIndex: ci.
						targetCls := (ruleArray at: 1) at: p.
						(cls isNil or: [ cls == targetCls or: [ cls inheritsFrom: targetCls ] ])
							ifFalse: [ ^ false ] ] ].
			kind = 3 ifTrue: [
				| traitId bitset byteIdx bitMask isMapped |
				traitId := starts at: p.
				bitset := (traitTbls notNil and: [ traitId between: 1 and: traitTbls size ])
					          ifTrue: [ traitTbls at: traitId ]
					          ifFalse: [ nil ].
				byteIdx := (ci bitShift: -3) + 1.
				bitMask := 1 bitShift: (ci bitAnd: 7).
				isMapped := preTbl notNil and: [
					            ci + 1 <= preTbl size and: [ (preTbl at: ci + 1) > 0 ] ].
				(isMapped and: [ bitset notNil and: [ byteIdx <= bitset size ] ])
					ifTrue: [ (((bitset at: byteIdx) bitAnd: bitMask) ~= 0) ifFalse: [ ^ false ] ]
					ifFalse: [
						| cls |
						cls := self classForClassIndex: ci.
						(cls isNil or: [
							 self behavior: cls includesOrInheritsTrait: ((ruleArray at: 1) at: p) ])
							ifFalse: [ ^ false ] ] ] ] ].
	^ true
]

{ #category : 'class index lookup' }
LLVMGenericDispatch class >> runtimeClassTagForObject: anObject [
	"Proxy-safe runtime Spur64 classIndex extraction using mirror primitive objectClass:."

	| cls |
	cls := thisContext objectClass: anObject.
	cls == SmallInteger ifTrue: [ ^ 1 ].
	cls == Character ifTrue: [ ^ 2 ].
	(LLVMAOTRuntimeABI isSmallFloat64Class: cls) ifTrue: [ ^ 4 ].
	^ self classTagForClass: cls
]

{ #category : 'system startup' }
LLVMGenericDispatch class >> shutDown: quitting [

	self allEntries do: [ :entry | entry cancelAsyncCompileSilently ].
	quitting == true ifTrue: [
		self allEntries do: [ :entry | entry uninstallNativeDispatcherSilently ] ]
]

{ #category : 'private - hierarchy' }
LLVMGenericDispatch class >> sortNameForBehavior: aBehavior [

	^ (aBehavior name ifNil: [ '' ]) asString
]

{ #category : 'system startup' }
LLVMGenericDispatch class >> startUp: resuming [

	resuming == true ifFalse: [ ^ self ].
	RegistryLock := Monitor new.
	HooksInstalled := false.
	self installSystemHooks.
	self allEntries do: [ :entry | entry markNativeDispatcherSessionReset ]
]

{ #category : 'querying' }
LLVMGenericDispatch class >> stats [
	"Answer a 9-entry Dictionary of generic dispatch telemetry counters."

	| arr |
	arr := self rawStats.
	^ Dictionary new
		  at: #cacheHits put: (arr at: 1);
		  at: #cacheMisses put: (arr at: 2);
		  at: #resolves put: (arr at: 3);
		  at: #orcDirectHits put: (arr at: 4);
		  at: #orcIndexHits put: (arr at: 5);
		  at: #ambiguousCount put: (arr at: 6);
		  at: #notFoundCount put: (arr at: 7);
		  at: #activeCacheEntries put: (arr at: 8);
		  at: #cacheFlushes put: (arr at: 9);
		  yourself
]

{ #category : 'private - registry' }
LLVMGenericDispatch class >> syncRegisteredTargetsLockedForEntry: anEntry from: oldSet to: newSet [

	| changed |
	changed := false.
	oldSet ifNotNil: [
		oldSet do: [ :m |
			(newSet includes: m) ifFalse: [
				changed := true.
				self targetMethodSet remove: m ifAbsent: [ ].
				(self targetToEntryMap at: m ifAbsent: [ nil ]) == anEntry ifTrue: [
					self targetToEntryMap removeKey: m ifAbsent: [ ] ].
				self originMethodMap removeKey: m ifAbsent: [ ] ] ] ].
	newSet do: [ :m |
		(self targetMethodSet includes: m) ifFalse: [ changed := true ].
		self targetMethodSet add: m.
		self targetToEntryMap at: m put: anEntry ].
	changed ifTrue: [ LLVMOrcEngine invalidateDefaultMethodHeaderIndex ]
]

{ #category : 'private - registry' }
LLVMGenericDispatch class >> targetMethodSet [

	^ TargetMethodSet ifNil: [ TargetMethodSet := IdentitySet new ]
]

{ #category : 'private - registry' }
LLVMGenericDispatch class >> targetToEntryMap [

	^ TargetToEntryMap ifNil: [ TargetToEntryMap := IdentityDictionary new ]
]

{ #category : 'private - comparing' }
LLVMGenericDispatch class >> types: typesA identicalTo: typesB [

	typesA size = typesB size ifFalse: [ ^ false ].
	1 to: typesA size do: [ :i |
		(typesA at: i) == (typesB at: i) ifFalse: [ ^ false ] ].
	^ true
]

{ #category : 'authoring' }
LLVMGenericDispatch class >> undefine: aSelector on: anOwnerClass [

	| entry |
	entry := self lock critical: [
		         | bySel removed |
		         bySel := self registry at: anOwnerClass ifAbsent: [ nil ].
		         removed := bySel ifNotNil: [
			                    bySel removeKey: aSelector asSymbol ifAbsent: [ nil ] ].
		         (bySel notNil and: [ bySel isEmpty ]) ifTrue: [
			         self registry removeKey: anOwnerClass ifAbsent: [ ] ].
		         removed ifNotNil: [
			         removed disposeLockedPreserveCurrentOwnerMethod: false ].
		         removed ].
	entry ifNil: [ ^ false ].
	self flushCache.
	^ true
]

{ #category : 'authoring' }
LLVMGenericDispatch class >> undefineAll [

	| entries |
	entries := self lock critical: [
		           | all |
		           all := OrderedCollection new.
		           self registry valuesDo: [ :bySel |
			           bySel valuesDo: [ :e | all add: e ] ].
		           self registry removeAll.
		           all do: [ :entry |
			           entry disposeLockedPreserveCurrentOwnerMethod: false ].
		           all asArray ].
	entries isNotEmpty ifTrue: [ self flushCache ].
	^ entries size
]

{ #category : 'class initialization' }
LLVMGenericDispatch class >> unload [

	[ self undefineAll ] on: Error do: [ :ignore | ].
	SystemAnnouncer uniqueInstance unsubscribe: self.
	HooksInstalled := false.
	[ SessionManager default unregisterClassNamed: self name ]
		on: Error
		do: [ :ignore | ]
]

{ #category : 'private - hierarchy' }
LLVMGenericDispatch class >> updateClassByIndexFromHierarchyAnnouncementLocked: anAnnouncement [

	| map addBeh removeBeh |
	SharedClassByIndex ifNil: [ ^ self ].
	anAnnouncement ifNil: [ ^ self ].
	map := SharedClassByIndex.
	addBeh := [ :beh |
		(beh notNil and: [ beh isBehavior and: [ (self isTraitObject: beh) not ] ]) ifTrue: [
			| ci |
			ci := self classTagForClass: beh.
			ci > 0 ifTrue: [ map at: ci put: beh ].
			beh classSide ifNotNil: [ :meta |
				| mci |
				mci := self classTagForClass: meta.
				mci > 0 ifTrue: [ map at: mci put: meta ] ] ] ].
	removeBeh := [ :beh |
		(beh notNil and: [ beh isBehavior ]) ifTrue: [
			map removeKey: (self classTagForClass: beh) ifAbsent: [ ].
			beh classSide ifNotNil: [ :meta |
				map removeKey: (self classTagForClass: meta) ifAbsent: [ ] ] ] ].

	(anAnnouncement respondsTo: #classRemoved) ifTrue: [
		removeBeh value: anAnnouncement classRemoved ].
	(anAnnouncement respondsTo: #classAdded) ifTrue: [
		addBeh value: anAnnouncement classAdded ].
	(anAnnouncement respondsTo: #classAffected) ifTrue: [
		(anAnnouncement respondsTo: #classRemoved) ifFalse: [
			addBeh value: anAnnouncement classAffected ] ].
	(anAnnouncement respondsTo: #newClassDefinition) ifTrue: [
		addBeh value: anAnnouncement newClassDefinition ]
]

{ #category : 'private - validation' }
LLVMGenericDispatch class >> validateRuntimeReceiver: aReceiver forTargetMethod: targetCm selector: aSelector ownerClass: anOwnerClass arguments: allArgs [
	"C1 runtime receiver compatibility check for Smalltalk fallback and callNextMethodWithArguments:."

	| rtCls mCls propCls ok |
	((self isCompiledMethodObject: targetCm) and: [
		 (self isGeneratedStubMethod: targetCm) not ]) ifFalse: [
		LLVMGenericDispatchError
			signalForSelector: aSelector
			ownerClass: anOwnerClass
			arguments: allArgs
			errorCode: 103
			message: 'Invalid target CompiledMethod (CompiledBlock or generic stub rejected)' ].

	rtCls := thisContext objectClass: aReceiver.
	mCls := targetCm methodClass.
	ok := mCls
		      ifNotNil: [
			      (self isTraitObject: mCls)
				      ifTrue: [ self behavior: rtCls includesOrInheritsTrait: mCls ]
				      ifFalse: [ rtCls == mCls or: [ rtCls inheritsFrom: mCls ] ] ]
		      ifNil: [
			      propCls := [ targetCm propertyAt: #llvmCompiledOnClass ifAbsent: [ nil ] ]
				                 on: Error
				                 do: [ nil ].
			      propCls
				      ifNotNil: [ rtCls == propCls or: [ rtCls inheritsFrom: propCls ] ]
				      ifNil: [ (self methodAccessesReceiverInstVars: targetCm) not ] ].
	ok ifFalse: [
		LLVMGenericDispatchError
			signalForSelector: aSelector
			ownerClass: anOwnerClass
			arguments: allArgs
			errorCode: 103
			message:
				'Receiver of class ' , (rtCls name ifNil: [ rtCls printString ]) asString
				, ' is incompatible with target methodClass '
				, (mCls ifNil: [ '<detached>' ] ifNotNil: [ mCls printString ]) ]
]

{ #category : 'private - validation' }
LLVMGenericDispatch class >> validateTargetMethod: aCompiledMethod expectedReceiverClass: expectedRcvrBehavior expectedNumArgs: expectedNumArgs selector: aSelector ownerClass: anOwnerClass role: roleString [
	"C1 & H5 compile-time target/fallback CompiledMethod validation:
	- Must be a real CompiledMethod (rejects CompiledBlock, closures, non-methods);
	- Must NOT be a generic stub (<llvmGeneratedGenericStub> or GDV1 descriptor);
	- Must match expectedNumArgs;
	- Must have a methodClass compatible with expectedRcvrBehavior (`expectedRcvrBehavior includesBehavior: cm methodClass`)."

	| mCls propCls compatible |
	(self isCompiledMethodObject: aCompiledMethod) ifFalse: [
		LLVMGenericDispatchError
			signalForSelector: aSelector
			ownerClass: anOwnerClass
			arguments: nil
			errorCode: 103
			message:
				'Generic ' , roleString , ' must be a CompiledMethod (not a CompiledBlock), got '
				, aCompiledMethod printString ].
	(self isGeneratedStubMethod: aCompiledMethod) ifTrue: [
		LLVMGenericDispatchError
			signalForSelector: aSelector
			ownerClass: anOwnerClass
			arguments: nil
			errorCode: 103
			message:
				'Generic dispatch stub cannot be registered as a ' , roleString , ' method' ].
	aCompiledMethod numArgs = expectedNumArgs ifFalse: [
		LLVMGenericDispatchError
			signalForSelector: aSelector
			ownerClass: anOwnerClass
			arguments: nil
			errorCode: 103
			message:
				'Target CompiledMethod numArgs (' , aCompiledMethod numArgs asString
				, ') does not match #' , aSelector asString , ' numArgs ('
				, expectedNumArgs asString , ')' ].

	mCls := aCompiledMethod methodClass.
	compatible := mCls
		              ifNotNil: [
			              (self isTraitObject: mCls)
				              ifTrue: [
					              self
						              behavior: expectedRcvrBehavior
						              includesOrInheritsTrait: mCls ]
				              ifFalse: [
					              mCls isBehavior and: [
						              expectedRcvrBehavior includesBehavior: mCls ] ] ]
		              ifNil: [
			              propCls := [
			                         aCompiledMethod
				                         propertyAt: #llvmCompiledOnClass
				                         ifAbsent: [ nil ] ]
				                         on: Error
				                         do: [ nil ].
			              propCls
				              ifNotNil: [ expectedRcvrBehavior includesBehavior: propCls ]
				              ifNil: [ (self methodAccessesReceiverInstVars: aCompiledMethod) not ] ].
	compatible ifFalse: [
		LLVMGenericDispatchError
			signalForSelector: aSelector
			ownerClass: anOwnerClass
			arguments: nil
			errorCode: 103
			message:
				'Incompatible ' , roleString , ' methodClass ' , mCls printString
				, ' for receiver constraint ' , expectedRcvrBehavior printString ]
]

{ #category : 'configuring' }
LLVMGenericDispatch >> addRuleForTypes: typesCollection predicate: aPredicateOrNil exact: exactBoolOrArray method: aCompiledMethod [

	| normTypes expectedRcvrCls matchKinds pred predSpec hint label newRule |
	(typesCollection isCollection and: [ typesCollection size = arity ]) ifFalse: [
		LLVMGenericDispatchError signal:
			'Generic signature size mismatch for #' , selector asString
			, ': expected ' , arity asString , ' type(s) (receiver + args), got '
			, typesCollection printString ].

	normTypes := typesCollection asArray collect: [ :t | self class normalizeTypeElement: t ].
	expectedRcvrCls := self expectedReceiverBehaviorForTypes: normTypes.
	self class
		validateTargetMethod: aCompiledMethod
		expectedReceiverClass: expectedRcvrCls
		expectedNumArgs: arity - 1
		selector: selector
		ownerClass: ownerClass
		role: 'rule target'.

	matchKinds := ByteArray new: arity.
	1 to: arity do: [ :i |
		| t isExactPos |
		t := normTypes at: i.
		isExactPos := exactBoolOrArray isCollection
			              ifTrue: [ (exactBoolOrArray at: i) == true ]
			              ifFalse: [ exactBoolOrArray == true ].
		matchKinds
			at: i
			put: (t isNil
					 ifTrue: [ 0 ]
					 ifFalse: [
						 (self class isTraitObject: t)
							 ifTrue: [ 3 ]
							 ifFalse: [ isExactPos ifTrue: [ 1 ] ifFalse: [ 2 ] ] ]) ].

	pred := LLVMDispatchPredicate coerce: aPredicateOrNil.
	pred ifNotNil: [ pred validateForArity: arity ].
	predSpec := pred ifNotNil: [ pred asSpecArray ].
	hint := pred ifNil: [ 0 ] ifNotNil: [ pred specificityWeight ].
	label := self formatRuleLabelForTypes: normTypes matchKinds: matchKinds predicate: pred.

	newRule := self class lock critical: [
		           | existingIdx oldTarget uniqueCm built |
		           self class ensureHierarchyUpToDateLocked.
		           normTypes do: [ :t |
			           (t notNil and: [
				            t isBehavior and: [ (self class isTraitObject: t) not ] ]) ifTrue: [
				           self class registerExtraBehavior: t ] ].
		           existingIdx := rules findFirst: [ :r |
			                          (self class types: (r at: 1) identicalTo: normTypes)
				                          and: [ (r at: 2) = matchKinds
				                          and: [
					                          (LLVMDispatchPredicate
						                           spec: (r at: 5)
						                           identicalTo: predSpec)
					                          and: [ (r at: 7) = hint ] ] ] ].
		           oldTarget := existingIdx > 0
			                        ifTrue: [ (rules at: existingIdx) at: 6 ]
			                        ifFalse: [ nil ].
		           uniqueCm := self class
			                       prepareUniqueTargetMethodLocked: aCompiledMethod
			                       forEntry: self
			                       replacing: oldTarget.
		           built := {
			                    normTypes.
			                    matchKinds.
			                    (WordArray new: arity).
			                    (WordArray new: arity).
			                    predSpec.
			                    uniqueCm.
			                    hint.
			                    label }.
		           existingIdx > 0
			           ifTrue: [ rules at: existingIdx put: built ]
			           ifFalse: [ rules add: built ].
		           self rebuildDescriptorLockedBumpEpoch: true.
		           existingIdx > 0
			           ifTrue: [ rules at: existingIdx ]
			           ifFalse: [ rules last ] ].

	self class flushCache.
	^ newRule
]

{ #category : 'accessing' }
LLVMGenericDispatch >> arity [

	^ arity
]

{ #category : 'compiling - orc' }
LLVMGenericDispatch >> awaitAsyncNativeDispatcherTimeoutMs: timeoutMsInteger [
	"Wait up to timeoutMsInteger milliseconds for any in-flight background ORC compilation of this generic entry to complete. Answers true if installed for the current epoch."

	| deadline proc |
	deadline := Time millisecondClockValue + (timeoutMsInteger max: 10).
	[
	proc := self class lock critical: [ asyncCompileProcess ].
	proc notNil and: [
		proc isTerminated not and: [ Time millisecondClockValue < deadline ] ] ]
		whileTrue: [ (Delay forMilliseconds: 5) wait ].
	^ self isCompiledForCurrentEpoch
]

{ #category : 'compiling - orc' }
LLVMGenericDispatch >> buildDecisionTreeIR [

	| eng layout descSnap epSnap sym ir |
	eng := self engine.
	layout := eng isAvailable
		          ifTrue: [ [ eng vmLayout ] on: Error do: [ LLVMTargetLayout defaultOffline ] ]
		          ifFalse: [ LLVMTargetLayout defaultOffline ].
	self class lock critical: [
		self class ensureHierarchyUpToDateLocked.
		descSnap := descriptor copy.
		epSnap := epoch.
		sym := self nextSymbolNameForEpoch: epSnap ].
	ir := LLVMGenericDecisionTreeCompiler new
		      descriptor: descSnap;
		      symbolName: sym;
		      targetLayout: layout;
		      buildIR.
	self class lock critical: [
		epoch = epSnap ifTrue: [
			compiledIR := ir.
			compiledSymbolName := sym ] ].
	^ ir
]

{ #category : 'private' }
LLVMGenericDispatch >> buildMethodHeaderForSelector: aSelector argNames: argNames [

	aSelector isUnary ifTrue: [ ^ aSelector asString ].
	aSelector isBinary ifTrue: [ ^ aSelector asString , ' ' , argNames first ].
	^ String streamContents: [ :s |
		  aSelector keywords withIndexDo: [ :kw :idx |
			  idx > 1 ifTrue: [ s space ].
			  s
				  nextPutAll: kw;
				  space;
				  nextPutAll: (argNames at: idx) ] ]
]

{ #category : 'lifecycle' }
LLVMGenericDispatch >> cancelAsyncCompileSilently [

	| proc |
	proc := self class lock critical: [
		        | p |
		        p := asyncCompileProcess.
		        asyncCompileProcess := nil.
		        p ].
	(proc notNil and: [ proc ~~ Processor activeProcess and: [ proc isTerminated not ] ])
		ifTrue: [ [ proc terminate ] on: Error do: [ :ignore | ] ]
]

{ #category : 'private' }
LLVMGenericDispatch >> collectTargetMethodsInto: anIdentitySet [

	rules do: [ :r |
		(r at: 6) ifNotNil: [ :cm | anIdentitySet add: cm ] ].
	fallbackMethod ifNotNil: [ :fb | anIdentitySet add: fb ]
]

{ #category : 'compiling - orc' }
LLVMGenericDispatch >> compileNativeDispatcher [

	^ self compileNativeDispatcherOptLevel: 2 async: false
]

{ #category : 'compiling - orc' }
LLVMGenericDispatch >> compileNativeDispatcherOptLevel: optLevel async: isAsyncBoolean [
	"Emit the LLVM 23 IR decision tree once for the current descriptor epoch and, when LLVMOrcEngine supports ABI v4 generic dispatchers, compile & install it into the VM.
	When `isAsyncBoolean` is true, schedules IR emission and ORC compilation on a background Smalltalk process off the UI thread."

	| eng descSnap epSnap sym layout ir unit |
	eng := self engine.
	eng isGenericDispatcherSupported ifFalse: [
		self buildDecisionTreeIR.
		^ false ].
	eng isEnabled ifFalse: [ eng enable ].

	self class lock critical: [
		disposed == true ifTrue: [ ^ false ].
		self class ensureHierarchyUpToDateLocked.
		descSnap := descriptor copy.
		epSnap := epoch.
		sym := self nextSymbolNameForEpoch: epSnap ].
	layout := eng vmLayout.

	isAsyncBoolean == true ifTrue: [
		| bgProc |
		self cancelAsyncCompileSilently.
		bgProc := [
		          [
		          | asyncIr asyncUnit shouldInstall |
		          asyncIr := LLVMGenericDecisionTreeCompiler new
			                     descriptor: descSnap;
			                     symbolName: sym;
			                     targetLayout: layout;
			                     buildIR.
		          shouldInstall := self class lock critical: [
			                           disposed ~~ true and: [ epoch = epSnap ] ].
		          shouldInstall ifTrue: [
			          asyncUnit := eng
				                       installGenericDispatcherId: dispatcherId
				                       epoch: epSnap
				                       ir: asyncIr
				                       symbol: sym
				                       optLevel: optLevel.
			          self class lock critical: [
				          (disposed ~~ true and: [ epoch = epSnap ])
					          ifTrue: [
						          compiledIR := asyncIr.
						          compiledSymbolName := sym.
						          compiledEpoch := epSnap.
						          orcUnit := asyncUnit ]
					          ifFalse: [
						          [ eng retireCodeUnit: asyncUnit ]
							          on: Error
							          do: [ :ignore | ] ] ] ] ]
			          on: Error
			          do: [ :ignore | ] ] newProcess.
		bgProc priority: Processor userBackgroundPriority.
		bgProc name: 'LLVMGenericDispatch async ORC ' , sym.
		self class lock critical: [ asyncCompileProcess := bgProc ].
		bgProc resume.
		^ true ].

	self cancelAsyncCompileSilently.
	ir := LLVMGenericDecisionTreeCompiler new
		      descriptor: descSnap;
		      symbolName: sym;
		      targetLayout: layout;
		      buildIR.
	unit := eng
		        installGenericDispatcherId: dispatcherId
		        epoch: epSnap
		        ir: ir
		        symbol: sym
		        optLevel: optLevel.
	self class lock critical: [
		(disposed ~~ true and: [ epoch = epSnap ])
			ifTrue: [
				compiledIR := ir.
				compiledSymbolName := sym.
				compiledEpoch := epSnap.
				orcUnit := unit ]
			ifFalse: [
				[ eng uninstallGenericDispatcherId: dispatcherId ]
					on: Error
					do: [ :ignore | ].
				^ false ] ].
	^ true
]

{ #category : 'accessing' }
LLVMGenericDispatch >> compiledAotEpoch [

	^ compiledAotEpoch
]

{ #category : 'accessing' }
LLVMGenericDispatch >> compiledEpoch [

	^ compiledEpoch
]

{ #category : 'accessing' }
LLVMGenericDispatch >> compiledIR [

	^ compiledIR ifNil: [ self buildDecisionTreeIR ]
]

{ #category : 'accessing' }
LLVMGenericDispatch >> compiledSymbolName [

	^ compiledSymbolName
]

{ #category : 'private' }
LLVMGenericDispatch >> computePolicyFlagsForRules: rulesCollection traits: traitsCollection [

	| flags |
	flags := policy == #clos
		         ifTrue: [ 1 ]
		         ifFalse: [ 0 ].
	(rulesCollection anySatisfy: [ :r | (r at: 5) notNil ]) ifTrue: [
		flags := flags bitOr: 2 ].
	traitsCollection isNotEmpty ifTrue: [
		flags := flags bitOr: 4 ].
	(rulesCollection anySatisfy: [ :r | self methodReferencesCallNextMethod: (r at: 6) ])
		ifTrue: [ flags := flags bitOr: 8 ].
	^ flags
]

{ #category : 'accessing' }
LLVMGenericDispatch >> descriptor [

	self class ensureHierarchyUpToDate.
	^ descriptor
]

{ #category : 'accessing' }
LLVMGenericDispatch >> dispatcherId [

	^ dispatcherId
]

{ #category : 'lifecycle' }
LLVMGenericDispatch >> disposeLockedPreserveCurrentOwnerMethod: preserveCurrentBoolean [
	"Dispose ORC units, unregister target methods, restore previousMethod (when our stub is still installed and preserveCurrentBoolean is false), and release dispatcherId. Caller holds self class lock."

	| oldSet currentCm |
	disposed := true.
	self cancelAsyncCompileSilently.
	self uninstallNativeDispatcherSilently.

	oldSet := registeredTargets ifNil: [ IdentitySet new ].
	registeredTargets := IdentitySet new.
	self class
		syncRegisteredTargetsLockedForEntry: self
		from: oldSet
		to: registeredTargets.

	currentCm := ownerClass compiledMethodAt: selector ifAbsent: [ nil ].
	(preserveCurrentBoolean not and: [
		 stubMethod notNil and: [ currentCm == stubMethod ] ]) ifTrue: [
		SystemAnnouncer uniqueInstance suspendAllWhile: [
			previousMethod
				ifNotNil: [ :prevCm |
					ownerClass addSelectorSilently: selector withMethod: prevCm.
					(previousProtocol notNil and: [
						 ownerClass respondsTo: #classify:under: ]) ifTrue: [
						[ ownerClass classify: selector under: previousProtocol ]
							on: Error
							do: [ :ignore | ] ].
					(ownerClass respondsTo: #removeEmptyProtocols) ifTrue: [
						[ ownerClass removeEmptyProtocols ] on: Error do: [ :ignore | ] ] ]
				ifNil: [
					[ ownerClass removeSelectorSilently: selector ]
						on: Error
						do: [
							[ ownerClass methodDict removeKey: selector ifAbsent: [ ] ]
								on: Error
								do: [ :ignore | ] ].
					(ownerClass respondsTo: #removeEmptyProtocols) ifTrue: [
						[ ownerClass removeEmptyProtocols ] on: Error do: [ :ignore | ] ] ] ] ].

	stubMethod := nil.
	previousMethod := nil.
	previousProtocol := nil.
	dispatcherId ifNotNil: [ :id |
		dispatcherId := nil.
		self class freeDispatcherId: id ]
]

{ #category : 'accessing' }
LLVMGenericDispatch >> engine [

	^ engine ifNil: [ engine := LLVMOrcEngine default ]
]

{ #category : 'accessing' }
LLVMGenericDispatch >> engine: anLLVMOrcEngine [

	engine := anLLVMOrcEngine
]

{ #category : 'accessing' }
LLVMGenericDispatch >> epoch [

	self class ensureHierarchyUpToDate.
	^ epoch
]

{ #category : 'private' }
LLVMGenericDispatch >> expectedReceiverBehaviorForTypes: normalizedTypesArray [

	| rcvrType |
	rcvrType := normalizedTypesArray at: 1.
	^ (rcvrType notNil and: [
		   rcvrType isBehavior and: [ (self class isTraitObject: rcvrType) not ] ])
		  ifTrue: [ rcvrType ]
		  ifFalse: [ ownerClass ]
]

{ #category : 'accessing' }
LLVMGenericDispatch >> fallbackMethod [

	^ fallbackMethod
]

{ #category : 'configuring' }
LLVMGenericDispatch >> fallbackMethod: aCompiledMethodOrNil [

	aCompiledMethodOrNil ifNotNil: [ :cm |
		self class
			validateTargetMethod: cm
			expectedReceiverClass: ownerClass
			expectedNumArgs: arity - 1
			selector: selector
			ownerClass: ownerClass
			role: 'fallback' ].
	self class lock critical: [
		self class ensureHierarchyUpToDateLocked.
		fallbackMethod := aCompiledMethodOrNil ifNotNil: [ :cm |
			                  self class
				                  prepareUniqueTargetMethodLocked: cm
				                  forEntry: self
				                  replacing: fallbackMethod ].
		self rebuildDescriptorLockedBumpEpoch: true ].
	self class flushCache
]

{ #category : 'private' }
LLVMGenericDispatch >> formatRuleLabelForTypes: typesArr matchKinds: kindsArr predicate: aPredicateOrNil [

	^ String streamContents: [ :s |
		  s nextPut: $(.
		  1 to: typesArr size do: [ :i |
			  | t k |
			  i > 1 ifTrue: [ s nextPutAll: ', ' ].
			  t := typesArr at: i.
			  k := kindsArr at: i.
			  k = 0 ifTrue: [ s nextPut: $* ].
			  k = 1 ifTrue: [
				  s
					  nextPut: $=;
					  nextPutAll: (t name ifNil: [ t printString ]) asString ].
			  k = 2 ifTrue: [ s nextPutAll: (t name ifNil: [ t printString ]) asString ].
			  k = 3 ifTrue: [
				  s
					  nextPutAll: 'Trait:';
					  nextPutAll: (t name ifNil: [ t printString ]) asString ] ].
		  s nextPut: $).
		  aPredicateOrNil ifNotNil: [ :p |
			  s
				  nextPutAll: ' where ';
				  print: p ] ]
]

{ #category : 'private - hooks' }
LLVMGenericDispatch >> handleSystemMethodChangedFrom: oldMethod to: newMethodOrNil [
	"Caller holds self class lock. Answers true if this entry changed and requires a cache flush."

	| changed updatedRules |
	disposed == true ifTrue: [ ^ false ].

	"H4: User replaced or removed our generic stub on ownerClass >> selector -> detach cleanly!"
	(stubMethod notNil and: [
		 oldMethod == stubMethod and: [ newMethodOrNil ~~ stubMethod ] ]) ifTrue: [
		self class detachEntryLocked: self preserveCurrentOwnerMethod: true.
		^ true ].

	changed := false.

	"M6: Refresh or clear fallbackMethod if its origin method was edited or removed"
	fallbackMethod ifNotNil: [ :fb |
		| fbOrigin |
		fbOrigin := self class originMethodForTarget: fb.
		(fb == oldMethod or: [ fbOrigin == oldMethod ]) ifTrue: [
			changed := true.
			newMethodOrNil
				ifNil: [ fallbackMethod := nil ]
				ifNotNil: [ :newCm |
					| oldHadPragma keepFallback |
					oldHadPragma := self class
						                method: oldMethod
						                hasMultiMethodFallbackPragmaForSelector: selector
						                owner: ownerClass.
					keepFallback := (oldHadPragma not or: [
						                 self class
							                 method: newCm
							                 hasMultiMethodFallbackPragmaForSelector: selector
							                 owner: ownerClass ]) and: [
						                [
						                self class
							                validateTargetMethod: newCm
							                expectedReceiverClass: ownerClass
							                expectedNumArgs: arity - 1
							                selector: selector
							                ownerClass: ownerClass
							                role: 'fallback'.
						                true ]
							                on: LLVMGenericDispatchError
							                do: [ false ] ].
					fallbackMethod := keepFallback
						                  ifTrue: [
							                  self class
								                  prepareUniqueTargetMethodLocked: newCm
								                  forEntry: self
								                  replacing: fb ]
						                  ifFalse: [ nil ] ] ] ].

	"M6: Refresh or detach any rule whose target origin method was edited or removed"
	updatedRules := OrderedCollection new: rules size.
	rules do: [ :rule |
		| cm originCm |
		cm := rule at: 6.
		originCm := self class originMethodForTarget: cm.
		(cm == oldMethod or: [ originCm == oldMethod ])
			ifFalse: [ updatedRules add: rule ]
			ifTrue: [
				changed := true.
				newMethodOrNil ifNotNil: [ :newCm |
					| expectedRcvr oldHadPragma canRefresh |
					expectedRcvr := self expectedReceiverBehaviorForTypes: (rule at: 1).
					oldHadPragma := self class
						                method: oldMethod
						                hasMultiMethodPragmaForSelector: selector
						                owner: ownerClass.
					canRefresh := (oldHadPragma not or: [
						               self class
							               method: newCm
							               hasMultiMethodPragmaForSelector: selector
							               owner: ownerClass ]) and: [
						              [
						              self class
							              validateTargetMethod: newCm
							              expectedReceiverClass: expectedRcvr
							              expectedNumArgs: arity - 1
							              selector: selector
							              ownerClass: ownerClass
							              role: 'rule target'.
						              true ]
							              on: LLVMGenericDispatchError
							              do: [ false ] ].
					canRefresh ifTrue: [
						| uniqueCm |
						uniqueCm := self class
							            prepareUniqueTargetMethodLocked: newCm
							            forEntry: self
							            replacing: cm.
						updatedRules add: {
								(rule at: 1).
								(rule at: 2).
								(rule at: 3).
								(rule at: 4).
								(rule at: 5).
								uniqueCm.
								(rule at: 7).
								(rule at: 8) } ] ] ] ].

	changed ifFalse: [ ^ false ].
	rules := updatedRules.
	self rebuildDescriptorLockedBumpEpoch: true.
	^ true
]

{ #category : 'initialization' }
LLVMGenericDispatch >> initializeSelector: aSelector ownerClass: anOwnerClass policy: aPolicySymbol [

	| existing |
	selector := aSelector asSymbol.
	ownerClass := anOwnerClass.
	arity := 1 + selector numArgs.
	policy := aPolicySymbol.
	epoch := 0.
	rules := OrderedCollection new.
	traitList := OrderedCollection new.
	traitTables := nil.
	fallbackMethod := nil.
	dispatcherId := self class nextDispatcherId.
	disposed := false.
	registeredTargets := IdentitySet new.
	asyncCompileProcess := nil.
	compiledEpoch := 0.
	compiledAotEpoch := 0.
	descriptor := Array new: 11.

	existing := ownerClass compiledMethodAt: selector ifAbsent: [ nil ].
	(existing notNil and: [ (self class isGeneratedStubMethod: existing) not ])
		ifTrue: [
			previousMethod := existing.
			previousProtocol := [ existing protocolName ]
				                    on: Error
				                    do: [ nil ] ]
		ifFalse: [
			previousMethod := nil.
			previousProtocol := nil ].

	self rebuildDescriptorLockedBumpEpoch: true.
	self installStubMethodOnOwnerClass
]

{ #category : 'private' }
LLVMGenericDispatch >> installStubMethodOnOwnerClass [
	"Compile the generic stub CompiledMethod onto ownerClass with non-clashing `__gd*` temporary/error names, `<llvmGeneratedGenericStub>` pragma in protocol `'generic-dispatch-generated'`, literalAt: 1 external call descriptor, and literalAt: 2 exact 11-slot GDV1 descriptor Array."

	| nargs argNames header argsExpr placeholder src compiler cm lit1 placeholderIdx |
	nargs := arity - 1.
	argNames := (1 to: nargs) collect: [ :i | '__gdA' , i asString ].
	header := self buildMethodHeaderForSelector: selector argNames: argNames.
	argsExpr := nargs = 0
		            ifTrue: [ '#()' ]
		            ifFalse: [ '{ ' , ('. ' join: argNames) , ' }' ].
	placeholder := #__llvmGenericDispatchDescPlaceholder__.
	src := String streamContents: [ :s |
		       s
			       nextPutAll: header;
			       lf;
			       tab;
			       nextPutAll:
				       '<primitive: ''primitiveMultiDispatch'' module: ''GenericDispatchVM'' error: __gdEc>';
			       lf;
			       tab;
			       nextPut: $<;
			       nextPutAll: self class generatedStubPragmaSelector asString;
			       nextPut: $>;
			       lf;
			       tab;
			       nextPutAll: '| __gdDesc |';
			       lf;
			       tab;
			       nextPutAll: '__gdDesc := #';
			       nextPutAll: placeholder asString;
			       nextPut: $.;
			       lf;
			       tab;
			       nextPutAll:
				       '^ LLVMGenericDispatch fallbackForDescriptor: __gdDesc errorCode: __gdEc receiver: self arguments: ';
			       nextPutAll: argsExpr ].

	compiler := ownerClass compiler.
	compiler source: src.
	(compiler respondsTo: #logged:) ifTrue: [ compiler logged: false ].
	cm := compiler compile.
	(cm respondsTo: #beWritableObject) ifTrue: [ cm beWritableObject ].
	lit1 := cm literalAt: 1.
	(lit1 isArray and: [
		 lit1 size >= 2 and: [
			 (lit1 at: 1) asString = 'GenericDispatchVM' and: [
				 (lit1 at: 2) asString = 'primitiveMultiDispatch' ] ] ]) ifFalse: [
		LLVMGenericDispatchError signal:
			'Unexpected literal 1 in compiled generic stub: ' , lit1 printString ].

	placeholderIdx := 0.
	2 to: cm numLiterals do: [ :li |
		(placeholderIdx = 0 and: [ (cm literalAt: li) == placeholder ]) ifTrue: [
			placeholderIdx := li ] ].
	placeholderIdx = 2 ifFalse: [
		LLVMGenericDispatchError signal:
			'Expected generic descriptor placeholder at literalAt: 2, found at '
			, placeholderIdx asString ].

	cm literalAt: 2 put: descriptor.
	(cm literalAt: 2) == descriptor ifFalse: [
		LLVMGenericDispatchError signal: 'Failed to patch generic descriptor into stub literalAt: 2' ].

	SystemAnnouncer uniqueInstance suspendAllWhile: [
		ownerClass addSelectorSilently: selector withMethod: cm.
		(ownerClass respondsTo: #classify:under:) ifTrue: [
			[ ownerClass classify: selector under: self class generatedStubProtocol ]
				on: Error
				do: [ :ignore | ] ] ].
	stubMethod := cm
]

{ #category : 'testing' }
LLVMGenericDispatch >> hasTraitRules [

	^ traitList isNotNil and: [ traitList isNotEmpty ]
]

{ #category : 'testing' }
LLVMGenericDispatch >> isCompiledForCurrentEpoch [

	| curEpoch |
	curEpoch := self epoch.
	^ orcUnit notNil and: [ orcUnit isValid and: [ compiledEpoch = curEpoch ] ]
]

{ #category : 'private - hierarchy' }
LLVMGenericDispatch >> markHierarchyDirtyLocked [
	"Called under self class lock on the clean->dirty hierarchy transition, and with trait rules on every later change:
	- If ownerClass>>selector is no longer our stub (hand-edited by user), detach cleanly;
	- Otherwise unregister native ORC dispatcher, nil preorderTable so C fallback uses exact superclass walks immediately (while refreshing lightweight trait bitsets if any trait rules exist), and bump epoch last."

	| newTraitTables newEpoch |
	disposed == true ifTrue: [ ^ self ].
	(stubMethod notNil and: [
		 (ownerClass compiledMethodAt: selector ifAbsent: [ nil ]) ~~ stubMethod ]) ifTrue: [
		self class detachEntryLocked: self preserveCurrentOwnerMethod: true.
		^ self ].

	compiledIR := nil.
	self cancelAsyncCompileSilently.
	self uninstallNativeDispatcherSilently.
	newTraitTables := traitList isEmpty
		                  ifTrue: [ nil ]
		                  ifFalse: [
			                  (traitList collect: [ :tr |
				                   self class buildTraitBitsetFor: tr ]) asArray ].
	traitTables := newTraitTables.
	newEpoch := epoch + 1.
	(descriptor respondsTo: #beWritableObject) ifTrue: [ descriptor beWritableObject ].
	descriptor
		at: 6 put: nil;
		at: 7 put: newTraitTables;
		at: 4 put: newEpoch.
	epoch := newEpoch
]

{ #category : 'private' }
LLVMGenericDispatch >> markNativeDispatcherSessionReset [

	asyncCompileProcess := nil.
	orcUnit := nil.
	compiledEpoch := 0.
	compiledAotEpoch := 0
]

{ #category : 'private' }
LLVMGenericDispatch >> methodReferencesCallNextMethod: aCompiledMethod [

	(self class isCompiledMethodObject: aCompiledMethod) ifFalse: [ ^ false ].
	1 to: aCompiledMethod numLiterals do: [ :i |
		| lit |
		lit := aCompiledMethod literalAt: i.
		(lit == #callNextMethod
			 or: [ lit == #callNextMethodWithArguments:
			 or: [ lit == #primitiveCallNextMethod ] ]) ifTrue: [ ^ true ].
		(lit isArray and: [
			 lit size >= 2 and: [ (lit at: 2) asString = 'primitiveCallNextMethod' ] ])
			ifTrue: [ ^ true ].
		((lit respondsTo: #isCompiledBlock) and: [ lit isCompiledBlock ]) ifTrue: [
			(self compiledBlockReferencesCallNextMethod: lit) ifTrue: [ ^ true ] ] ].
	^ false
]

{ #category : 'private' }
LLVMGenericDispatch >> compiledBlockReferencesCallNextMethod: aCompiledBlock [

	1 to: aCompiledBlock numLiterals - 1 do: [ :i |
		| lit |
		lit := aCompiledBlock literalAt: i.
		(lit == #callNextMethod
			 or: [ lit == #callNextMethodWithArguments:
			 or: [ lit == #primitiveCallNextMethod ] ]) ifTrue: [ ^ true ].
		((lit respondsTo: #isCompiledBlock) and: [ lit isCompiledBlock ]) ifTrue: [
			(self compiledBlockReferencesCallNextMethod: lit) ifTrue: [ ^ true ] ] ].
	^ false
]

{ #category : 'private' }
LLVMGenericDispatch >> nextSymbolNameForEpoch: anEpochInteger [

	^ 'llvm_gd_' , dispatcherId asString , '_e' , anEpochInteger asString
	  , '_u' , self class nextSymbolSequence asString
]

{ #category : 'accessing' }
LLVMGenericDispatch >> orcUnit [

	^ orcUnit
]

{ #category : 'accessing' }
LLVMGenericDispatch >> ownerClass [

	^ ownerClass
]

{ #category : 'accessing' }
LLVMGenericDispatch >> policy [

	^ policy
]

{ #category : 'configuring' }
LLVMGenericDispatch >> policy: aPolicySymbol [

	| norm changed |
	norm := self class normalizePolicy: aPolicySymbol.
	changed := self class lock critical: [
		           self class ensureHierarchyUpToDateLocked.
		           policy == norm
			           ifTrue: [ false ]
			           ifFalse: [
				           policy := norm.
				           self rebuildDescriptorLockedBumpEpoch: true.
				           true ] ].
	changed ifTrue: [ self class flushCache ]
]

{ #category : 'accessing' }
LLVMGenericDispatch >> policyFlags [

	^ self descriptor at: 3
]

{ #category : 'accessing' }
LLVMGenericDispatch >> previousMethod [

	^ previousMethod
]

{ #category : 'compiling - orc' }
LLVMGenericDispatch >> previewDecisionTreeIR [
	"Read-only decision-tree IR builder for presenters/inspectors: never mutates compiledIR, compiledSymbolName, compiledEpoch, or compiledAotEpoch."

	| eng layout descSnap epSnap existingIr previewSym |
	eng := self engine.
	layout := eng isAvailable
		          ifTrue: [ [ eng vmLayout ] on: Error do: [ LLVMTargetLayout defaultOffline ] ]
		          ifFalse: [ LLVMTargetLayout defaultOffline ].
	self class lock critical: [
		self class ensureHierarchyUpToDateLocked.
		(compiledIR notNil and: [ compiledEpoch = epoch ]) ifTrue: [
			existingIr := compiledIR ].
		descSnap := descriptor copy.
		epSnap := epoch ].
	existingIr ifNotNil: [ ^ existingIr ].
	previewSym := 'llvm_gd_' , (descSnap at: 11) asString , '_e' , epSnap asString.
	^ LLVMGenericDecisionTreeCompiler new
		  descriptor: descSnap;
		  symbolName: previewSym;
		  targetLayout: layout;
		  buildIR
]

{ #category : 'printing' }
LLVMGenericDispatch >> printOn: aStream [

	super printOn: aStream.
	aStream
		nextPut: $(;
		nextPutAll: (LLVMGenericDispatchError formatOwner: ownerClass selector: selector);
		nextPutAll: ' arity=';
		print: arity;
		nextPutAll: ' policy=';
		print: policy;
		nextPutAll: ' rules=';
		print: self rules size;
		nextPutAll: ' epoch=';
		print: self epoch;
		nextPut: $)
]

{ #category : 'private' }
LLVMGenericDispatch >> rebuildDescriptorAndBumpEpoch: shouldFlushBoolean [

	self class lock critical: [
		self class ensureHierarchyUpToDateLocked.
		self rebuildDescriptorLockedBumpEpoch: true ].
	shouldFlushBoolean == true ifTrue: [ self class flushCache ]
]

{ #category : 'private' }
LLVMGenericDispatch >> rebuildDescriptorLockedBumpEpoch: bumpEpochBoolean [
	"M2 atomic descriptor rebuild (caller holds self class lock):
	- Checks H4: if stubMethod was replaced on ownerClass by a user hand-edit, detaches cleanly instead of overwriting;
	- Takes one consistent { preTable. intervals } snapshot;
	- Allocates fresh 8-slot rule tuples and a fresh rules Array (never mutating live rule tuples in place);
	- Publishes descriptor slots with desc[3] (`epoch`, 1-based slot 4) written LAST."

	| snapshot preTable intervals traitsOrdered traitIdMap newTraitTables freshRules newFlags newEpoch oldSet newSet |
	disposed == true ifTrue: [ ^ self ].
	(stubMethod notNil and: [
		 (ownerClass compiledMethodAt: selector ifAbsent: [ nil ]) ~~ stubMethod ]) ifTrue: [
		self class detachEntryLocked: self preserveCurrentOwnerMethod: true.
		^ self ].

	self class registerExtraBehavior: ownerClass.
	rules do: [ :rule |
		(rule at: 1) do: [ :t |
			(t notNil and: [ t isBehavior and: [ (self class isTraitObject: t) not ] ]) ifTrue: [
				self class registerExtraBehavior: t ] ] ].

	snapshot := self class hierarchySnapshotLocked.
	preTable := snapshot first.
	intervals := snapshot second.

	compiledIR := nil.
	self cancelAsyncCompileSilently.
	self uninstallNativeDispatcherSilently.

	traitsOrdered := OrderedCollection new.
	traitIdMap := IdentityDictionary new.
	rules do: [ :rule |
		| types kinds |
		types := rule at: 1.
		kinds := rule at: 2.
		1 to: arity do: [ :p |
			(kinds at: p) = 3 ifTrue: [
				| tr |
				tr := types at: p.
				(traitIdMap includesKey: tr) ifFalse: [
					traitsOrdered add: tr.
					traitIdMap at: tr put: traitsOrdered size ] ] ] ].

	traitList := traitsOrdered.
	newTraitTables := traitList isEmpty
		                  ifTrue: [ nil ]
		                  ifFalse: [
			                  (traitList collect: [ :tr |
				                   self class
					                   buildTraitBitsetFor: tr
					                   minMaxClassIndex: preTable size ]) asArray ].
	traitTables := newTraitTables.

	freshRules := Array new: rules size.
	1 to: rules size do: [ :idx |
		| oldRule types kinds starts spans |
		oldRule := rules at: idx.
		types := oldRule at: 1.
		kinds := oldRule at: 2.
		starts := WordArray new: arity.
		spans := WordArray new: arity.
		1 to: arity do: [ :p |
			| kind t |
			kind := kinds at: p.
			t := types at: p.
			kind = 0 ifTrue: [
				starts at: p put: 0.
				spans at: p put: 0 ].
			kind = 1 ifTrue: [
				starts at: p put: (self class classTagForClass: t).
				spans at: p put: 0 ].
			kind = 2 ifTrue: [
				| interval |
				interval := intervals at: t ifAbsent: [ #( 0 0 ) ].
				starts at: p put: interval first.
				spans at: p put: interval second ].
			kind = 3 ifTrue: [
				starts at: p put: (traitIdMap at: t).
				spans at: p put: 0 ] ].
		freshRules at: idx put: {
				types.
				kinds.
				starts.
				spans.
				(oldRule at: 5).
				(oldRule at: 6).
				(oldRule at: 7).
				(oldRule at: 8) } ].
	rules := freshRules asOrderedCollection.

	newFlags := self computePolicyFlagsForRules: freshRules traits: traitList.
	newEpoch := bumpEpochBoolean == true
		            ifTrue: [ epoch + 1 ]
		            ifFalse: [ epoch max: 1 ].

	(descriptor respondsTo: #beWritableObject) ifTrue: [ descriptor beWritableObject ].
	descriptor
		at: 1 put: self class descriptorMagic;
		at: 2 put: arity;
		at: 3 put: newFlags;
		at: 5 put: freshRules;
		at: 6 put: preTable;
		at: 7 put: newTraitTables;
		at: 8 put: selector;
		at: 9 put: ownerClass;
		at: 10 put: fallbackMethod;
		at: 11 put: dispatcherId;
		at: 4 put: newEpoch.
	epoch := newEpoch.

	oldSet := registeredTargets ifNil: [ IdentitySet new ].
	newSet := IdentitySet new.
	self collectTargetMethodsInto: newSet.
	registeredTargets := newSet.
	self class
		syncRegisteredTargetsLockedForEntry: self
		from: oldSet
		to: newSet
]

{ #category : 'private' }
LLVMGenericDispatch >> referencesTargetMethod: aCompiledMethod [

	fallbackMethod == aCompiledMethod ifTrue: [ ^ true ].
	^ rules anySatisfy: [ :r | (r at: 6) == aCompiledMethod ]
]

{ #category : 'private - hierarchy' }
LLVMGenericDispatch >> refreshFromCleanHierarchyLocked [
	"Refresh preorder intervals and trait bitsets after a dirty hierarchy batch rebuild. Note: markHierarchyDirtyLocked already bumped epoch once when entering dirty state; if epoch was not yet bumped, rebuildDescriptorLockedBumpEpoch: false preserves monotonic epoch without double-bumping."

	self rebuildDescriptorLockedBumpEpoch: false
]

{ #category : 'private' }
LLVMGenericDispatch >> refreshHierarchyTablesAndBumpEpoch [

	self rebuildDescriptorAndBumpEpoch: false
]

{ #category : 'configuring' }
LLVMGenericDispatch >> removeSignature: typesCollection [

	| normTypes removed |
	(typesCollection isCollection and: [ typesCollection size = arity ]) ifFalse: [ ^ false ].
	normTypes := typesCollection asArray collect: [ :t | self class normalizeTypeElement: t ].
	removed := self class lock critical: [
		           | beforeSize |
		           self class ensureHierarchyUpToDateLocked.
		           beforeSize := rules size.
		           rules := rules reject: [ :r |
			                    self class types: (r at: 1) identicalTo: normTypes ].
		           rules size < beforeSize
			           ifTrue: [
				           self rebuildDescriptorLockedBumpEpoch: true.
				           true ]
			           ifFalse: [ false ] ].
	removed ifTrue: [ self class flushCache ].
	^ removed
]

{ #category : 'configuring' }
LLVMGenericDispatch >> removeSignature: typesCollection exact: exactBoolOrArray where: aPredicateOrNil [
	"Remove a specific rule variant matching typesCollection, per-position exactness, and predicate."

	| normTypes matchKinds pred predSpec hint removed |
	(typesCollection isCollection and: [ typesCollection size = arity ]) ifFalse: [ ^ false ].
	normTypes := typesCollection asArray collect: [ :t | self class normalizeTypeElement: t ].
	matchKinds := ByteArray new: arity.
	1 to: arity do: [ :i |
		| t isExactPos |
		t := normTypes at: i.
		isExactPos := exactBoolOrArray isCollection
			              ifTrue: [ (exactBoolOrArray at: i) == true ]
			              ifFalse: [ exactBoolOrArray == true ].
		matchKinds
			at: i
			put: (t isNil
					 ifTrue: [ 0 ]
					 ifFalse: [
						 (self class isTraitObject: t)
							 ifTrue: [ 3 ]
							 ifFalse: [ isExactPos ifTrue: [ 1 ] ifFalse: [ 2 ] ] ]) ].
	pred := LLVMDispatchPredicate coerce: aPredicateOrNil.
	predSpec := pred ifNotNil: [ pred asSpecArray ].
	hint := pred ifNil: [ 0 ] ifNotNil: [ pred specificityWeight ].

	removed := self class lock critical: [
		           | beforeSize |
		           self class ensureHierarchyUpToDateLocked.
		           beforeSize := rules size.
		           rules := rules reject: [ :r |
			                    (self class types: (r at: 1) identicalTo: normTypes)
				                    and: [ (r at: 2) = matchKinds
				                    and: [
					                    (LLVMDispatchPredicate
						                     spec: (r at: 5)
						                     identicalTo: predSpec)
					                    and: [ (r at: 7) = hint ] ] ] ].
		           rules size < beforeSize
			           ifTrue: [
				           self rebuildDescriptorLockedBumpEpoch: true.
				           true ]
			           ifFalse: [ false ] ].
	removed ifTrue: [ self class flushCache ].
	^ removed
]

{ #category : 'accessing' }
LLVMGenericDispatch >> rules [

	^ self descriptor at: 5
]

{ #category : 'accessing' }
LLVMGenericDispatch >> selector [

	^ selector
]

{ #category : 'accessing' }
LLVMGenericDispatch >> stubMethod [

	^ stubMethod
]

{ #category : 'private' }
LLVMGenericDispatch >> symbolNameForEpoch: anEpochInteger [

	^ self nextSymbolNameForEpoch: anEpochInteger
]

{ #category : 'accessing' }
LLVMGenericDispatch >> traitTables [

	self class ensureHierarchyUpToDate.
	^ traitTables
]

{ #category : 'lifecycle' }
LLVMGenericDispatch >> uninstallAndDispose [

	self class lock critical: [
		self class detachEntryLocked: self preserveCurrentOwnerMethod: false ]
]

{ #category : 'lifecycle' }
LLVMGenericDispatch >> uninstallNativeDispatcherSilently [

	| eng |
	eng := self engine.
	(orcUnit notNil or: [ compiledEpoch > 0 ]) ifTrue: [
		(dispatcherId notNil and: [ eng isGenericDispatcherSupported ]) ifTrue: [
			[ eng uninstallGenericDispatcherId: dispatcherId ]
				on: Error
				do: [ :ignore | ] ] ].
	orcUnit := nil.
	compiledEpoch := 0.
	compiledAotEpoch := 0
]
