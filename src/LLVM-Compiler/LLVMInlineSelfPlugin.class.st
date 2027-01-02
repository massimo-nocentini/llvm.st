"
I am an opt-in OpalCompiler AST plugin (`LLVMPragmaPlugin`) that inlines explicitly listed `self` helper sends at compile time with zero closure allocation, strict compile-time validation, and automatic dependency tracking.

Priority: `110` (runs before `LLVMTailRecursionPlugin` at `100`, `LLVMAOTPragmaPlugin` at `90`, and `LLVMJitPragmaPlugin` at `85`, so helpers inlined into tail-recursive or AOT/JIT-annotated methods compose cleanly).

Supported pragma forms:

```smalltalk
sumTransformed: n
	<llvmInlineSelf: #(step:)>
	| acc |
	acc := 0.
	1 to: n do: [ :i | acc := acc + (self step: i) ].
	^ acc

sumChecked: n
	<llvmInlineSelf: #(step:) mode: #checked>
	...

sumUnchecked: n
	<llvmInlineSelf: #(step:) mode: #unchecked>
	...
```

- **`#checked`** (default): evaluates arguments left-to-right exactly once into fresh temporaries and guards each inlined site with `self class == DefiningClass ifTrue: [ <inlined> ] ifFalse: [ self helper: ... ]` (referencing `DefiningClass` by global binding when named). Exact-class calls run inline with zero send and zero closure overhead; subclass overrides fall back dynamically without re-evaluating arguments.
- **`#unchecked`**: emits the inlined body directly with no class guard. Verified at compile time against all current subclasses (`allSubclasses`); if a subclass later adds an override while I am installed, my `SystemAnnouncer` handler catches the conflict, logs a warning to `Transcript`, and recompiles the caller without inlining instead of raising an unhandled error.

## Compile-time safety & validation

At compile time I attach an Opal error notice (`OCCodeError` on Pharo 14+, `CodeError` on Pharo 12–13) if:
- duplicate `<llvmInlineSelf:>` / `<llvmInlineSelf:mode:>` pragmas appear on the same method;
- the selector list is not a non-empty literal Array of unique `Symbol`s;
- the mode (when given) is not strictly `#checked` or `#unchecked`;
- the method belongs to a trait or has no `methodClass`;
- a listed selector is unknown in `methodClass`, or (in `#unchecked` mode) overridden by any subclass;
- a listed selector is sent to `self` inside a cascade (`self a: 1; b: 2`);
- a resolved helper method has a primitive, lacks source code, references `thisContext` or `super`, has `<llvmTailRecursive>` / `<llvmTailRecursive:>` or `<llvmGenerator>`, has `<llvmCallCC>` when the caller does not, contains a non-local `^` in a non-inlined block or a `^` inside an inlined loop (`whileTrue:`, `whileFalse:`, `whileTrue`, `whileFalse`, `repeat`, `to:do:`, `to:by:do:`, `timesRepeat:`), has an unstructured mid-body return, forms a direct or indirect inlining cycle, or references a non-local variable whose binding differs between helper class and caller class (or is shadowed by a caller local).

## Transitive inlining & dependency tracking

- Helpers that carry `<llvmInlineSelf:>` or call other listed selectors are inlined transitively up to depth `3` with cycle detection.
- Installing me (`LLVMInlineSelfPlugin install` or `LLVMCompiler install`) — or compiling any named class via per-class opt-in (`LLVMCompiler configureCompiler:`) or post-load recompilation (`LLVMCompiler recompileInlineSelfMethods`, `recompileInlineSelfMethodsInPackage:`, `recompileInlineSelfMethodsInClass:`) — automatically subscribes to `SystemAnnouncer` (`MethodAdded`, `MethodModified`, `MethodRemoved`, `ClassRemoved`, `ClassModifiedClassDefinition`) so editing or removing a helper or changing the class hierarchy along the lookup chain automatically recompiles affected callers (with a re-entrancy guard) and prunes removed classes. This includes helpers that the caller class, or a class along that chain, gets from a trait: directly, through another trait, or under an alias. When a caller is compiled with `permitFaulty: true` (such as during alphabetical Monticello/Tonel package loading) before a listed helper exists, I record a pending dependency so `MethodAdded` automatically recompiles the caller once the helper finishes loading. Uninstalling unsubscribes and clears the registry.
"
Class {
	#name : 'LLVMInlineSelfPlugin',
	#superclass : 'LLVMPragmaPlugin',
	#instVars : [
		'usedNames',
		'localShadowNames',
		'definingClass',
		'siteCounter',
		'inlinedCount',
		'recordedHelpers',
		'hasError',
		'activeErrorNode',
		'missingHelperSelectors'
	],
	#classInstVars : [
		'dependenciesBySelector',
		'callerToHelpers',
		'recompilingCallers',
		'bypassedCallers',
		'registryMutex'
	],
	#category : 'LLVM-Compiler',
	#package : 'LLVM-Compiler'
}

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> bypassedCallers [

	^ bypassedCallers ifNil: [ bypassedCallers := Set new ]
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> callerToHelpers [

	^ callerToHelpers ifNil: [ callerToHelpers := Dictionary new ]
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> clearDependencies [
	"Clear all recorded helper -> caller dependencies"

	self registryMutex critical: [
		dependenciesBySelector := Dictionary new.
		callerToHelpers := Dictionary new ]
]

{ #category : 'accessing' }
LLVMInlineSelfPlugin class >> defaultPriority [

	^ 110
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> dependenciesBySelector [

	^ dependenciesBySelector ifNil: [ dependenciesBySelector := Dictionary new ]
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> dependentsOfSelector: aHelperSelector [
	"Answer a copy of the set of (callerClass -> callerSelector) associations currently depending on aHelperSelector"

	^ self registryMutex critical: [
		  (self dependenciesBySelector
			   at: aHelperSelector
			   ifAbsent: [ #(  ) ]) copy ]
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> ensureSubscribed [
	"Verify active subscription on SystemAnnouncer uniqueInstance and subscribe if absent"

	(SystemAnnouncer uniqueInstance hasSubscriber: self) ifTrue: [ ^ self ].
	self subscribeToSystemAnnouncements
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> handleClassModifiedClassDefinition: anAnnouncement [
	"Re-validate registered callers in the affected class hierarchy when a class definition or superclass changes"

	| modified oldClass affected behaviors |
	modified := anAnnouncement classAffected.
	oldClass := (anAnnouncement respondsTo: #oldClassDefinition)
		            ifTrue: [ anAnnouncement oldClassDefinition ]
		            ifFalse: [ nil ].
	modified ifNil: [ ^ self ].
	(oldClass notNil and: [ oldClass ~~ modified ]) ifTrue: [
		self unregisterAllCallersForBehavior: oldClass.
		self unregisterAllCallersForBehavior: oldClass classSide ].

	"The users of a trait already have their new methods here"
	behaviors := IdentitySet with: modified instanceSide.
	self collectTraitUsersOf: modified instanceSide changing: #(  ) into: behaviors selectors: Set new.
	affected := OrderedCollection new.
	self registryMutex critical: [
		callerToHelpers ifNotNil: [
			callerToHelpers keys copy do: [ :callerAssoc |
				| callerClass callerSelector |
				callerClass := callerAssoc key.
				callerSelector := callerAssoc value.
				(callerClass isObsolete or: [ (callerClass includesSelector: callerSelector) not ])
					ifTrue: [ self unregisterCallerUnlocked: callerSelector in: callerClass ]
					ifFalse: [
						| cInst matchesOld |
						cInst := callerClass instanceSide.
						matchesOld := oldClass notNil and: [
							              oldClass isBehavior and: [
								              oldClass instanceSide inheritsFrom: cInst ] ].
						(matchesOld or: [ self isBehavior: cInst relatedToAnyOf: behaviors ]) ifTrue: [
							affected add: callerAssoc ] ] ] ] ].

	affected do: [ :callerAssoc |
		self
			recompileDependentCaller: callerAssoc value
			in: callerAssoc key ]
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> handleClassRemoved: anAnnouncement [
	"Prune removed classes (instance and class side) from the dependency registry so they are never retained"

	| removed |
	removed := (anAnnouncement respondsTo: #classRemoved)
		           ifTrue: [ anAnnouncement classRemoved ]
		           ifFalse: [ anAnnouncement classAffected ].
	removed ifNil: [ ^ self ].
	self unregisterAllCallersForBehavior: removed.
	self unregisterAllCallersForBehavior: removed classSide
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> handleMethodAdded: anAnnouncement [

	self
		handleMethodChangeOn: anAnnouncement methodClass
		selector: anAnnouncement selector
		isRemoval: false
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> handleMethodChangeOn: aBehavior selector: aSelector isRemoval: isRemoval [

	| affected behaviors selectors |
	(aBehavior isNil or: [ aSelector isNil ]) ifTrue: [ ^ self ].
	isRemoval
		ifTrue: [ self unregisterCaller: aSelector in: aBehavior ]
		ifFalse: [
			(aBehavior includesSelector: aSelector) ifTrue: [
				(self inlineSelfSpecForMethod: (aBehavior compiledMethodAt: aSelector))
					ifNil: [ self unregisterCaller: aSelector in: aBehavior ] ] ].

	(dependenciesBySelector isNil or: [ dependenciesBySelector isEmpty ]) ifTrue: [ ^ self ].

	behaviors := IdentitySet with: aBehavior.
	selectors := Set with: aSelector.
	self collectTraitUsersOf: aBehavior changing: { aSelector } into: behaviors selectors: selectors.
	affected := Set new.
	self registryMutex critical: [
		selectors do: [ :changedSelector |
			(dependenciesBySelector at: changedSelector ifAbsent: [ #(  ) ]) copy do: [ :callerAssoc |
				| callerClass callerSelector |
				callerClass := callerAssoc key.
				callerSelector := callerAssoc value.
				(callerClass isObsolete or: [ (callerClass includesSelector: callerSelector) not ])
					ifTrue: [ self unregisterCallerUnlocked: callerSelector in: callerClass ]
					ifFalse: [
						(self isBehavior: callerClass relatedToAnyOf: behaviors) ifTrue: [
							affected add: callerAssoc ] ] ] ] ].
	affected isEmpty ifTrue: [ ^ self ].
	aBehavior isTrait ifTrue: [
		self updateUsersOfTrait: aBehavior selector: aSelector isRemoval: isRemoval ].

	affected do: [ :callerAssoc |
		self
			recompileDependentCaller: callerAssoc value
			in: callerAssoc key
			skipIfMissingHelpers: isRemoval not ]
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> handleMethodModified: anAnnouncement [

	self
		handleMethodChangeOn: anAnnouncement methodClass
		selector: anAnnouncement selector
		isRemoval: false
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> handleMethodRemoved: anAnnouncement [

	self
		handleMethodChangeOn: anAnnouncement methodClass
		selector: anAnnouncement selector
		isRemoval: true
]

{ #category : 'inspecting' }
LLVMInlineSelfPlugin class >> inlineSelfSpecForMethod: aCompiledMethod [
	"Answer a Dictionary (#selectors -> Array, #mode -> #checked|#unchecked) for a valid <llvmInlineSelf:> pragma on aCompiledMethod, or nil if absent/invalid"

	^ self inlineSelfSpecForMethod: aCompiledMethod ifInvalid: [ :msg | nil ]
]

{ #category : 'inspecting' }
LLVMInlineSelfPlugin class >> inlineSelfSpecForMethod: aCompiledMethod ifInvalid: invalidBlock [
	"Answer a Dictionary (#selectors -> Array, #mode -> #checked|#unchecked) for a valid <llvmInlineSelf:> pragma on aCompiledMethod, nil if absent, or the value of invalidBlock with a diagnostic message if malformed or duplicated"

	| selectors matching pragma selList seen mode |
	selectors := self pragmaSelectors.
	matching := aCompiledMethod pragmas select: [ :p | selectors includes: p selector ].
	matching isEmpty ifTrue: [ ^ nil ].
	matching size > 1 ifTrue: [
		^ invalidBlock value: 'Duplicate <llvmInlineSelf:> pragma' ].
	pragma := matching first.
	selList := pragma arguments first.
	(selList class == Array and: [ selList isEmpty not ]) ifFalse: [
		^ invalidBlock value: '<llvmInlineSelf:> selector list must be a non-empty literal Array of Symbols' ].
	seen := IdentitySet new.
	selList do: [ :each |
		each isSymbol ifFalse: [
			^ invalidBlock value: '<llvmInlineSelf:> selector list must contain only Symbols, got ' , each printString ].
		(seen includes: each) ifTrue: [
			^ invalidBlock value: 'Duplicate selector #' , each , ' in <llvmInlineSelf:>' ].
		seen add: each ].
	mode := pragma selector == #llvmInlineSelf:
		        ifTrue: [ #checked ]
		        ifFalse: [
			        | rawMode |
			        rawMode := pragma arguments second.
			        (self validModes identityIncludes: rawMode) ifFalse: [
				        ^ invalidBlock value:
					          'Invalid <llvmInlineSelf:mode:> mode: expected #checked or #unchecked, got '
					          , rawMode printString ].
			        rawMode ].
	^ Dictionary new
		  at: #selectors put: selList;
		  at: #mode put: mode;
		  yourself
]

{ #category : 'installing' }
LLVMInlineSelfPlugin class >> install [
	"Register myself as a default OpalCompiler parse plugin, recompile installed <llvmInlineSelf:> methods, and subscribe to system method-change announcements"

	| plugins |
	plugins := self compilationContextClass defaultParseTransformationPlugins.
	(plugins includes: self) ifTrue: [
		self ensureSubscribed.
		^ self ].
	self compilationContextClass addDefaultParseTransformationPlugin: self.
	self recompileAnnotatedMethods.
	self ensureSubscribed
]

{ #category : 'testing' }
LLVMInlineSelfPlugin class >> isBypassedCaller: aSelector in: aBehavior [

	bypassedCallers ifNil: [ ^ false ].
	^ bypassedCallers includes: aBehavior -> aSelector
]

{ #category : 'testing' }
LLVMInlineSelfPlugin class >> isSubscribed [

	^ SystemAnnouncer uniqueInstance hasSubscriber: self
]

{ #category : 'constants' }
LLVMInlineSelfPlugin class >> maxInlineDepth [

	^ 3
]

{ #category : 'accessing' }
LLVMInlineSelfPlugin class >> pragmaSelectors [

	^ #( #llvmInlineSelf: #llvmInlineSelf:mode: )
]

{ #category : 'private' }
LLVMInlineSelfPlugin class >> findPackageNamed: aPackageName [
	"Look up a package by String or Symbol across Pharo 14+ (PackageOrganizer) and Pharo 12-13 (RPackageOrganizer), or answer aPackageName directly if it is already a package object."

	| org |
	aPackageName isString ifFalse: [ ^ aPackageName ].
	org := (Smalltalk globals
		        at: #PackageOrganizer
		        ifAbsent: [ Smalltalk globals at: #RPackageOrganizer ifAbsent: [ nil ] ])
		       ifNotNil: [ :cls | cls default ].
	org ifNil: [
		self error: 'No package organizer available in this image' ].
	^ org
		  packageNamed: aPackageName asString
		  ifAbsent: [
			  org
				  packageNamed: aPackageName asSymbol
				  ifAbsent: [ self error: 'Package not found: ' , aPackageName asString ] ]
]

{ #category : 'private' }
LLVMInlineSelfPlugin class >> inlineSelfMethodsInBehavior: aBehavior [

	| result |
	result := OrderedCollection new.
	(aBehavior isNil or: [ aBehavior isTrait ]) ifTrue: [ ^ result ].
	aBehavior localMethods do: [ :method |
		((self inlineSelfSpecForMethod: method) notNil and: [ method hasSourceCode ])
			ifTrue: [ result add: method ] ].
	^ result
]

{ #category : 'installing' }
LLVMInlineSelfPlugin class >> recompileAnnotatedMethods [
	"Recompile all installed local <llvmInlineSelf:> methods in Smalltalk globals in dependency-safe order (helpers before callers)."

	| methods ordered |
	methods := OrderedCollection new.
	Smalltalk globals allClassesAndTraits do: [ :classOrTrait |
		classOrTrait isTrait ifFalse: [
			{ classOrTrait. classOrTrait classSide } do: [ :behavior |
				methods addAll: (self inlineSelfMethodsInBehavior: behavior) ] ] ].
	ordered := self sortMethodsInDependencyOrder: methods.
	ordered do: [ :method |
		| behavior sel |
		behavior := method methodClass.
		sel := method selector.
		(behavior notNil and: [ behavior isObsolete not and: [ behavior includesSelector: sel ] ])
			ifTrue: [
				[ behavior recompile: sel ]
					on: self compileErrorClass
					do: [ :err | "Skip invalid methods so one broken pragma never aborts recompiling the rest" ] ] ]
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> recompileDependentCaller: callerSelector in: callerClass [
	"Recompile callerClass>>callerSelector with re-entrancy protection, falling back cleanly without inlining if any helper is missing or invalid."

	^ self
		  recompileDependentCaller: callerSelector
		  in: callerClass
		  skipIfMissingHelpers: false
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> recompileDependentCaller: callerSelector in: callerClass skipIfMissingHelpers: skipIfMissingHelpers [
	"Recompile callerClass>>callerSelector with re-entrancy protection.
	When skipIfMissingHelpers is true (MethodAdded/MethodModified during multi-helper alphabetical loading), if any selector listed in the caller's <llvmInlineSelf:> spec is still missing on callerClass, return early without triggering strict recompilation, bypass, or a spurious Transcript fallback warning, keeping pending dependencies intact until the final helper arrives.
	When skipIfMissingHelpers is false (e.g. MethodRemoved or ClassModifiedClassDefinition), always recompile so stale inlined code from a removed or lost helper is invalidated and falls back cleanly without inlining."

	| key active callerMethod |
	(callerClass isObsolete or: [ (callerClass includesSelector: callerSelector) not ])
		ifTrue: [ ^ self ].
	callerMethod := callerClass >> callerSelector.
	callerMethod hasSourceCode ifFalse: [ ^ self ].
	skipIfMissingHelpers ifTrue: [
		(self inlineSelfSpecForMethod: callerMethod) ifNotNil: [ :spec |
			((spec at: #selectors) anySatisfy: [ :sel |
				 (callerClass lookupSelector: sel) isNil ]) ifTrue: [ ^ self ] ] ].
	key := callerClass -> callerSelector.
	active := self recompilingCallers.
	(active includes: key) ifTrue: [ ^ self ].
	active add: key.
	[
		[ self recompileMethodForDependentCaller: callerSelector in: callerClass ]
			on: self compileErrorClass
			do: [ :err |
				| className |
				className := callerClass name ifNil: [ 'an anonymous class' ].
				Transcript
					show: '[LLVMInlineSelfPlugin] Recompiling ' , className , '>>#' , callerSelector
						, ' without inlining: ' , err messageText;
					cr.
				self bypassedCallers add: key.
				[ callerClass recompile: callerSelector ]
					ensure: [ self bypassedCallers remove: key ifAbsent: [  ] ] ] ]
		ensure: [ active remove: key ifAbsent: [  ] ]
]

{ #category : 'recompiling' }
LLVMInlineSelfPlugin class >> recompileInlineSelfMethods [
	"Scan all installed local <llvmInlineSelf:> / <llvmInlineSelf:mode:> methods in Smalltalk globals and recompile each in dependency-safe order (helpers before callers) with LLVMCompiler parse plugins enabled. Answer the collection of recompiled CompiledMethods."

	| methods |
	methods := OrderedCollection new.
	Smalltalk globals allClassesAndTraits do: [ :classOrTrait |
		classOrTrait isTrait ifFalse: [
			{ classOrTrait. classOrTrait classSide } do: [ :behavior |
				methods addAll: (self inlineSelfMethodsInBehavior: behavior) ] ] ].
	^ self recompileInlineSelfMethodsCollection: methods
]

{ #category : 'recompiling' }
LLVMInlineSelfPlugin class >> recompileInlineSelfMethodsCollection: aMethodCollection [
	"Recompile each method in aMethodCollection in dependency-safe order (helpers before callers) with LLVMCompiler parse plugins enabled, skipping invalid methods safely. Answer the OrderedCollection of newly installed CompiledMethods."

	| ordered recompiled |
	ordered := self sortMethodsInDependencyOrder: aMethodCollection.
	recompiled := OrderedCollection new: ordered size.
	ordered do: [ :method |
		[
			(self recompileMethodWithPlugins: method) ifNotNil: [ :newMethod |
				recompiled add: newMethod ] ]
			on: self compileErrorClass
			do: [ :err | "Skip invalid methods so one broken pragma never aborts recompiling the rest" ] ].
	^ recompiled
]

{ #category : 'recompiling' }
LLVMInlineSelfPlugin class >> recompileInlineSelfMethodsInClass: aBehavior [
	"Recompile all installed local <llvmInlineSelf:> / <llvmInlineSelf:mode:> methods on aBehavior (and its class side when passed an instance-side class) in dependency-safe order with LLVMCompiler parse plugins enabled. Answer the collection of recompiled CompiledMethods."

	| methods behaviors |
	(aBehavior isNil or: [ aBehavior isTrait ]) ifTrue: [ ^ OrderedCollection new ].
	behaviors := aBehavior isClassSide
		             ifTrue: [ { aBehavior } ]
		             ifFalse: [ { aBehavior. aBehavior classSide } ].
	methods := OrderedCollection new.
	behaviors do: [ :behavior |
		methods addAll: (self inlineSelfMethodsInBehavior: behavior) ].
	^ self recompileInlineSelfMethodsCollection: methods
]

{ #category : 'recompiling' }
LLVMInlineSelfPlugin class >> recompileInlineSelfMethodsInPackage: aPackageName [
	"Recompile all installed local <llvmInlineSelf:> / <llvmInlineSelf:mode:> methods defined in the package named aPackageName (or Package/RPackage instance), including extension methods, in dependency-safe order with LLVMCompiler parse plugins enabled. Answer the collection of recompiled CompiledMethods."

	| pkg methods |
	pkg := self findPackageNamed: aPackageName.
	methods := OrderedCollection new.
	pkg methods do: [ :method |
		(method isCompiledMethod and: [
			 method hasSourceCode and: [
				 method methodClass notNil and: [
					 method methodClass isTrait not and: [
						 method origin == method methodClass and: [
							 (self inlineSelfSpecForMethod: method) notNil ] ] ] ] ])
			ifTrue: [ methods add: method ] ].
	^ self recompileInlineSelfMethodsCollection: methods
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> recompileMethodForDependentCaller: callerSelector in: callerClass [
	"Recompile callerClass>>callerSelector strictly (permitFaulty: false) with LLVMInlineSelfPlugin enabled so compile errors (e.g. #unchecked subclass override conflict or missing helper) raise compileErrorClass and trigger graceful fallback, while preserving sourcePointer/#source without logging to the changes file."

	| oldMethod compiler newMethod |
	oldMethod := callerClass compiledMethodAt: callerSelector.
	compiler := callerClass compiler.
	(compiler compilationContext astParseTransformPlugins includes: self) ifFalse: [
		compiler := LLVMCompiler configureCompiler: compiler ].
	compiler source: oldMethod sourceCode.
	(compiler respondsTo: #permitFaulty:) ifTrue: [ compiler permitFaulty: false ].
	(compiler respondsTo: #logged:) ifTrue: [ compiler logged: false ].
	newMethod := compiler compile.
	callerSelector == newMethod selector ifFalse: [
		self error:
			'Selector changed while recompiling '
			, (callerClass name ifNil: [ 'an anonymous class' ]) , '>>#' , callerSelector ].
	oldMethod hasSourcePointer
		ifTrue: [ newMethod sourcePointer: oldMethod sourcePointer ]
		ifFalse: [
			oldMethod
				propertyAt: #source
				ifPresent: [ :code | newMethod propertyAt: #source put: code ] ].
	callerClass addSelectorSilently: callerSelector withMethod: newMethod.
	^ newMethod
]

{ #category : 'private' }
LLVMInlineSelfPlugin class >> recompileMethodWithPlugins: aCompiledMethod [
	"Recompile aCompiledMethod strictly with all LLVMCompiler parse plugins enabled (even if LLVMCompiler is not globally installed), preserving sourcePointer/#source and method protocol without writing to the changes file. Answer the newly installed CompiledMethod or nil if obsolete/sourceless."

	| behavior selector oldMethod compiler newMethod |
	behavior := aCompiledMethod methodClass.
	selector := aCompiledMethod selector.
	(behavior isNil or: [ behavior isObsolete or: [ (behavior includesSelector: selector) not ] ])
		ifTrue: [ ^ nil ].
	oldMethod := behavior compiledMethodAt: selector.
	oldMethod hasSourceCode ifFalse: [ ^ nil ].
	compiler := LLVMCompiler configureCompiler: behavior compiler.
	compiler source: oldMethod sourceCode.
	(compiler respondsTo: #permitFaulty:) ifTrue: [ compiler permitFaulty: false ].
	(compiler respondsTo: #logged:) ifTrue: [ compiler logged: false ].
	newMethod := compiler compile.
	selector == newMethod selector ifFalse: [ ^ nil ].
	oldMethod hasSourcePointer
		ifTrue: [ newMethod sourcePointer: oldMethod sourcePointer ]
		ifFalse: [
			oldMethod
				propertyAt: #source
				ifPresent: [ :code | newMethod propertyAt: #source put: code ] ].
	behavior addSelectorSilently: selector withMethod: newMethod.
	^ newMethod
]

{ #category : 'private' }
LLVMInlineSelfPlugin class >> sortMethodsInDependencyOrder: aMethodCollection [
	"Topologically sort aMethodCollection so helpers appear before callers, breaking ties deterministically by display name and guarding against cycles."

	| sorted methodSet visited visiting ordered |
	sorted := aMethodCollection asArray sorted: [ :a :b |
		          (LLVMAOTProfileExporter methodDisplayNameFor: a)
		          <= (LLVMAOTProfileExporter methodDisplayNameFor: b) ].
	methodSet := IdentitySet withAll: sorted.
	visited := IdentitySet new.
	visiting := IdentitySet new.
	ordered := OrderedCollection new: sorted size.
	sorted do: [ :method |
		self
			visitMethod: method
			inSet: methodSet
			visited: visited
			visiting: visiting
			into: ordered ].
	^ ordered
]

{ #category : 'private' }
LLVMInlineSelfPlugin class >> visitMethod: aMethod inSet: methodSet visited: visited visiting: visiting into: ordered [

	| spec cls |
	(visited includes: aMethod) ifTrue: [ ^ self ].
	(visiting includes: aMethod) ifTrue: [ ^ self ].
	visiting add: aMethod.
	cls := aMethod methodClass.
	spec := self inlineSelfSpecForMethod: aMethod.
	(cls notNil and: [ spec notNil ]) ifTrue: [
		(spec at: #selectors) do: [ :helperSel |
			(cls lookupSelector: helperSel) ifNotNil: [ :helperMethod |
				(methodSet includes: helperMethod) ifTrue: [
					self
						visitMethod: helperMethod
						inSet: methodSet
						visited: visited
						visiting: visiting
						into: ordered ] ] ] ].
	visiting remove: aMethod ifAbsent: [  ].
	visited add: aMethod.
	ordered add: aMethod
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> recompilingCallers [

	^ recompilingCallers ifNil: [ recompilingCallers := Set new ]
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> registerCaller: callerSelector in: callerClass helpers: aHelperSelectorCollection [
	"Record that callerClass>>callerSelector depends on each selector in aHelperSelectorCollection.
	Skip anonymous classes (which have no global name and never emit ClassRemoved) to avoid retaining them."

	| key helpers |
	(callerClass isNil or: [ callerSelector isNil ]) ifTrue: [ ^ self ].
	(callerClass instanceSide isAnonymous or: [ callerClass instanceSide name isNil ])
		ifTrue: [ ^ self ].
	self registryMutex critical: [
		self unregisterCallerUnlocked: callerSelector in: callerClass.
		aHelperSelectorCollection isEmpty ifTrue: [ ^ self ].
		self ensureSubscribed.
		key := callerClass -> callerSelector.
		helpers := Set withAll: aHelperSelectorCollection.
		self callerToHelpers at: key put: helpers.
		helpers do: [ :sel |
			(self dependenciesBySelector
				 at: sel
				 ifAbsentPut: [ Set new ]) add: key ] ]
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> registryMutex [

	^ registryMutex ifNil: [ registryMutex := Mutex new ]
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> subscribeToSystemAnnouncements [

	(SystemAnnouncer uniqueInstance hasSubscriber: self) ifTrue: [ ^ self ].
	SystemAnnouncer uniqueInstance
		when: MethodAdded send: #handleMethodAdded: to: self;
		when: MethodModified send: #handleMethodModified: to: self;
		when: MethodRemoved send: #handleMethodRemoved: to: self.
	(Smalltalk globals at: #ClassRemoved ifAbsent: [ nil ]) ifNotNil: [ :cls |
		SystemAnnouncer uniqueInstance
			when: cls send: #handleClassRemoved: to: self ].
	(Smalltalk globals at: #ClassModifiedClassDefinition ifAbsent: [ nil ]) ifNotNil: [ :cls |
		SystemAnnouncer uniqueInstance
			when: cls send: #handleClassModifiedClassDefinition: to: self ]
]

{ #category : 'installing' }
LLVMInlineSelfPlugin class >> uninstall [
	"Unsubscribe from system announcements, clear dependencies, remove myself from default parse plugins, and recompile installed <llvmInlineSelf:> methods"

	| plugins |
	self unsubscribeFromSystemAnnouncements.
	self clearDependencies.
	plugins := self compilationContextClass defaultParseTransformationPlugins.
	(plugins includes: self) ifFalse: [ ^ self ].
	plugins remove: self ifAbsent: [  ].
	self recompileAnnotatedMethods
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> unregisterAllCallersForBehavior: aBehavior [
	"Remove all recorded caller dependencies belonging to aBehavior"

	| toRemove |
	aBehavior ifNil: [ ^ self ].
	self registryMutex critical: [
		(callerToHelpers isNil or: [ callerToHelpers isEmpty ]) ifTrue: [ ^ self ].
		toRemove := callerToHelpers keys select: [ :assoc | assoc key == aBehavior ].
		toRemove do: [ :assoc |
			self unregisterCallerUnlocked: assoc value in: assoc key ] ]
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> unregisterCaller: callerSelector in: callerClass [
	"Remove any previously recorded dependencies for callerClass>>callerSelector"

	(callerClass isNil or: [ callerSelector isNil ]) ifTrue: [ ^ self ].
	self registryMutex critical: [
		self unregisterCallerUnlocked: callerSelector in: callerClass ]
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> unregisterCallerUnlocked: callerSelector in: callerClass [

	| key oldHelpers |
	(callerToHelpers isNil or: [ callerToHelpers isEmpty ]) ifTrue: [ ^ self ].
	key := callerClass -> callerSelector.
	oldHelpers := callerToHelpers removeKey: key ifAbsent: [ ^ self ].
	dependenciesBySelector ifNil: [ ^ self ].
	oldHelpers do: [ :sel |
		dependenciesBySelector at: sel ifPresent: [ :set |
			set remove: key ifAbsent: [  ].
			set isEmpty ifTrue: [
				dependenciesBySelector removeKey: sel ifAbsent: [  ] ] ] ]
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> unsubscribeFromSystemAnnouncements [

	SystemAnnouncer uniqueInstance unsubscribe: self
]

{ #category : 'constants' }
LLVMInlineSelfPlugin class >> validModes [

	^ #( #checked #unchecked )
]

{ #category : 'ast building' }
LLVMInlineSelfPlugin >> appendHoistedTemps: aTempNameCollection toSequence: aSequenceNode [

	| existing newTemps |
	aTempNameCollection isEmpty ifTrue: [ ^ self ].
	existing := aSequenceNode temporaryNames asSet.
	newTemps := aSequenceNode temporaries asOrderedCollection.
	aTempNameCollection do: [ :tn |
		(existing includes: tn) ifFalse: [
			existing add: tn.
			newTemps add: (self varNode: tn) ] ].
	aSequenceNode temporaries: newTemps
]

{ #category : 'analysis' }
LLVMInlineSelfPlugin >> block: aBlockNode assignsToVariableNamed: aVarName [

	aBlockNode nodesDo: [ :node |
		(node isAssignment and: [ node variable name = aVarName ]) ifTrue: [ ^ true ] ].
	^ false
]

{ #category : 'analysis' }
LLVMInlineSelfPlugin >> collectUsedNamesIn: aNode [

	localShadowNames := Set new.
	self
		collectLocalDeclaredNamesIn: aNode
		forBehavior: definingClass
		into: localShadowNames.
	usedNames := localShadowNames copy.
	aNode nodesDo: [ :node |
		node isVariable ifTrue: [ usedNames add: node name asSymbol ] ]
]

{ #category : 'analysis' }
LLVMInlineSelfPlugin >> containsNonInlinedBlockIn: aNode [
	"Answer true if aNode contains any BlockNode not inlined by Opal (so its captured temps must stay block-scoped inside loops)"

	aNode isBlock ifTrue: [ ^ true ].
	aNode isMessage ifTrue: [
		(self isInlinedLoopMessage: aNode) ifTrue: [
			((self isInlinedLoopReceiverIn: aNode)
				 ifTrue: [ self containsNonInlinedBlockIn: aNode receiver body ]
				 ifFalse: [ self containsNonInlinedBlockIn: aNode receiver ])
				ifTrue: [ ^ true ].
			aNode arguments withIndexDo: [ :arg :idx |
				((self isInlinedLoopBlockArg: arg at: idx in: aNode)
					 ifTrue: [ self containsNonInlinedBlockIn: arg body ]
					 ifFalse: [ self containsNonInlinedBlockIn: arg ]) ifTrue: [ ^ true ] ].
			^ false ].
		(self containsNonInlinedBlockIn: aNode receiver) ifTrue: [ ^ true ].
		aNode arguments withIndexDo: [ :arg :idx |
			((self isInlinedConditionalBlockArg: arg at: idx in: aNode)
				 ifTrue: [ self containsNonInlinedBlockIn: arg body ]
				 ifFalse: [ self containsNonInlinedBlockIn: arg ]) ifTrue: [ ^ true ] ].
		^ false ].
	^ aNode children anySatisfy: [ :child |
		  self containsNonInlinedBlockIn: child ]
]

{ #category : 'analysis' }
LLVMInlineSelfPlugin >> containsReturnIn: aNode [

	aNode nodesDo: [ :node |
		node isReturn ifTrue: [ ^ true ] ].
	^ false
]

{ #category : 'transforming' }
LLVMInlineSelfPlugin >> convertReturnSequence: aSequenceNode helperSelector: helperSel implicitValue: implicitNode errorNode: errorNode [
	"Convert aSequenceNode (already renamed, with no non-local or loop returns) into a statement list with zero ReturnNodes whose last statement yields the helper's return value.
	Signal a compile error and answer nil if an unstructured mid-body return is found."

	^ self
		  convertReturnStatements: aSequenceNode statements
		  from: 1
		  helperSelector: helperSel
		  implicitValue: implicitNode
		  errorNode: errorNode
]

{ #category : 'transforming' }
LLVMInlineSelfPlugin >> convertReturnStatements: statements from: startIndex helperSelector: helperSel implicitValue: implicitNode errorNode: errorNode [

	| stmt hasMore |
	startIndex > statements size ifTrue: [
		^ OrderedCollection with: implicitNode copy ].
	stmt := statements at: startIndex.
	hasMore := startIndex < statements size.

	"Case 1: explicit return `^ expr` — evaluate expr and drop any unreachable trailing statements"
	stmt isReturn ifTrue: [
		(self containsReturnIn: stmt value) ifTrue: [
			self
				signalError: 'Cannot inline #' , helperSel , ': complex return expression cannot be structured into a single-exit expression'
				on: errorNode.
			^ nil ].
		^ OrderedCollection with: stmt value ].

	"Case 2: statement contains no returns"
	(self containsReturnIn: stmt) ifFalse: [
		| result |
		result := OrderedCollection with: stmt.
		hasMore
			ifTrue: [
				| rest |
				rest := self
					        convertReturnStatements: statements
					        from: startIndex + 1
					        helperSelector: helperSel
					        implicitValue: implicitNode
					        errorNode: errorNode.
				rest ifNil: [ ^ nil ].
				result addAll: rest ]
			ifFalse: [
				result add: implicitNode copy ].
		^ result ].

	"Case 3: single-shot inlined conditional guard clause containing `^`"
	(self isSingleShotConditionalMessage: stmt) ifTrue: [
		^ self
			  convertReturnConditional: stmt
			  remainingStatements: statements
			  nextIndex: startIndex + 1
			  helperSelector: helperSel
			  implicitValue: implicitNode
			  errorNode: errorNode ].

	self
		signalError: 'Cannot inline #' , helperSel , ': complex mid-body return cannot be structured into a single-exit expression'
		on: errorNode.
	^ nil
]

{ #category : 'transforming' }
LLVMInlineSelfPlugin >> convertReturnConditional: aMessageNode remainingStatements: statements nextIndex: nextIndex helperSelector: helperSel implicitValue: implicitNode errorNode: errorNode [

	| sel recv args |
	(self containsReturnIn: aMessageNode receiver) ifTrue: [
		self
			signalError: 'Cannot inline #' , helperSel , ': complex mid-body return in conditional receiver'
			on: errorNode.
		^ nil ].
	sel := aMessageNode selector.
	recv := aMessageNode receiver.
	args := aMessageNode arguments.

	"1-branch guard clauses: ifTrue:, ifFalse:, ifNil:, ifNotNil:"
	args size = 1 ifTrue: [
		| branchBlock branchStmts restStmts elseSelector |
		branchBlock := args first.
		(self sequenceAlwaysReturns: branchBlock body) ifFalse: [
			self
				signalError: 'Cannot inline #' , helperSel , ': complex mid-body return cannot be structured into a single-exit expression'
				on: errorNode.
			^ nil ].
		branchStmts := self
			               convertReturnSequence: branchBlock body
			               helperSelector: helperSel
			               implicitValue: implicitNode
			               errorNode: errorNode.
		branchStmts ifNil: [ ^ nil ].
		restStmts := self
			             convertReturnStatements: statements
			             from: nextIndex
			             helperSelector: helperSel
			             implicitValue: implicitNode
			             errorNode: errorNode.
		restStmts ifNil: [ ^ nil ].
		elseSelector := self twoBranchSelectorFor: sel.
		^ OrderedCollection with: (self
				   message: recv
				   selector: elseSelector
				   arguments: {
						   self
							   rebuildBlock: branchBlock
							   withStatements: branchStmts.
						   self blockNode: (self sequenceNode: restStmts) }) ].

	"2-branch conditionals: ifTrue:ifFalse:, ifFalse:ifTrue:, ifNil:ifNotNil:, ifNotNil:ifNil:"
	args size = 2 ifTrue: [
		| b1 b2 b1Always b2Always b1HasRet b2HasRet s1 s2 restStmts |
		b1 := args first.
		b2 := args second.
		b1Always := self sequenceAlwaysReturns: b1 body.
		b2Always := self sequenceAlwaysReturns: b2 body.
		b1HasRet := self containsReturnIn: b1 body.
		b2HasRet := self containsReturnIn: b2 body.
		(b1Always and: [ b2Always ]) ifTrue: [
			s1 := self convertReturnSequence: b1 body helperSelector: helperSel implicitValue: implicitNode errorNode: errorNode.
			s1 ifNil: [ ^ nil ].
			s2 := self convertReturnSequence: b2 body helperSelector: helperSel implicitValue: implicitNode errorNode: errorNode.
			s2 ifNil: [ ^ nil ].
			^ OrderedCollection with: (self
					   message: recv
					   selector: sel
					   arguments: {
							   self rebuildBlock: b1 withStatements: s1.
							   self rebuildBlock: b2 withStatements: s2 }) ].
		(b1Always and: [ b2HasRet not ]) ifTrue: [
			s1 := self convertReturnSequence: b1 body helperSelector: helperSel implicitValue: implicitNode errorNode: errorNode.
			s1 ifNil: [ ^ nil ].
			restStmts := self convertReturnStatements: statements from: nextIndex helperSelector: helperSel implicitValue: implicitNode errorNode: errorNode.
			restStmts ifNil: [ ^ nil ].
			s2 := b2 body statements asOrderedCollection , restStmts.
			^ OrderedCollection with: (self
					   message: recv
					   selector: sel
					   arguments: {
							   self rebuildBlock: b1 withStatements: s1.
							   self rebuildBlock: b2 withStatements: s2 }) ].
		(b2Always and: [ b1HasRet not ]) ifTrue: [
			s2 := self convertReturnSequence: b2 body helperSelector: helperSel implicitValue: implicitNode errorNode: errorNode.
			s2 ifNil: [ ^ nil ].
			restStmts := self convertReturnStatements: statements from: nextIndex helperSelector: helperSel implicitValue: implicitNode errorNode: errorNode.
			restStmts ifNil: [ ^ nil ].
			s1 := b1 body statements asOrderedCollection , restStmts.
			^ OrderedCollection with: (self
					   message: recv
					   selector: sel
					   arguments: {
							   self rebuildBlock: b1 withStatements: s1.
							   self rebuildBlock: b2 withStatements: s2 }) ] ].

	self
		signalError: 'Cannot inline #' , helperSel , ': complex mid-body return cannot be structured into a single-exit expression'
		on: errorNode.
	^ nil
]

{ #category : 'transforming' }
LLVMInlineSelfPlugin >> expandCallSite: aMessageNode selectorModes: selectorModes depth: depth visited: visitedSelectors alreadyCheckedExactClass: alreadyChecked enclosingLocals: enclosingLocals valueUsed: valueUsed hoistTarget: hoistTarget [
	"Expand `self helper: e1 ...` and answer a Dictionary with #setup, #result, #temps, #interval, or nil if a compile error occurred."

	| sel effectiveMode callInterval rewrittenArgs preservedNodes helperMethod helperAst helperClass k helperArgNames helperTempNames argTempNames tempNames renameMap clonedBody bodyStmts initStmts inlinedStmts childModes childVisited childChecked argAssignStmts setupStmts resultExpr temps prevErrorNode |
	prevErrorNode := activeErrorNode.
	depth = 0 ifTrue: [ activeErrorNode := aMessageNode ].
	^ [
	sel := aMessageNode selector.
	effectiveMode := selectorModes at: sel.
	callInterval := aMessageNode sourceInterval.

	"1. Rewrite argument expressions first in caller's context (left-to-right)"
	rewrittenArgs := aMessageNode arguments collect: [ :argExpr |
		                 self
			                 rewriteExpression: argExpr
			                 selectorModes: selectorModes
			                 depth: depth
			                 visited: visitedSelectors
			                 alreadyCheckedExactClass: alreadyChecked
			                 enclosingLocals: enclosingLocals
			                 hoistTarget: hoistTarget ].
	hasError ifTrue: [ ^ nil ].
	preservedNodes := IdentitySet withAll: rewrittenArgs.

	"2. Lookup and validate helper method"
	helperMethod := definingClass lookupSelector: sel.
	helperMethod ifNil: [
		missingHelperSelectors ifNotNil: [ missingHelperSelectors add: sel ].
		self
			signalError: 'Unknown <llvmInlineSelf:> selector #' , sel , ' in ' , (definingClass name ifNil: [ 'anonymous class' ])
			on: aMessageNode.
		^ nil ].
	helperAst := self
		             parseAndValidateHelper: helperMethod
		             selector: sel
		             mode: effectiveMode
		             visited: visitedSelectors
		             enclosingLocals: enclosingLocals
		             errorNode: aMessageNode.
	helperAst ifNil: [ ^ nil ].
	helperClass := helperMethod methodClass.
	recordedHelpers add: sel.

	"3. Allocate unique per-call-site temporary names for args and helper locals"
	siteCounter := siteCounter + 1.
	k := siteCounter.
	helperArgNames := helperAst argumentNames.
	helperTempNames := helperAst body temporaryNames.
	argTempNames := (helperArgNames collect: [ :name |
		                 self freshTempName: '__inl' , k printString , '_' , name ]) asOrderedCollection.
	tempNames := (helperTempNames collect: [ :name |
		              self freshTempName: '__inl' , k printString , '_' , name ]) asOrderedCollection.

	"4. Clone and rename helper body (args, temps, inner block args/temps)"
	renameMap := Dictionary new.
	helperArgNames with: argTempNames do: [ :orig :fresh |
		renameMap at: orig asSymbol put: fresh ].
	helperTempNames with: tempNames do: [ :orig :fresh |
		renameMap at: orig asSymbol put: fresh ].
	clonedBody := helperAst body copy.
	clonedBody temporaries: OrderedCollection new.
	self
		renameVariablesIn: clonedBody
		withMap: renameMap
		siteIndex: k.
	"The renamed temporaries of conditional blocks are already unique: declare them with the other helper locals, so that step 7 resets them once per inlined call"
	tempNames addAll: (self hoistConditionalTemporariesIn: clonedBody naming: [ :name | name ]).

	"5. Convert helper returns into a single-exit statement list"
	bodyStmts := self
		             convertReturnSequence: clonedBody
		             helperSelector: sel
		             implicitValue: self selfNode
		             errorNode: aMessageNode.
	bodyStmts ifNil: [ ^ nil ].

	"6. Transitive inlining up to maxInlineDepth.
	The converted outer helper body's last statement IS its return value, so sequenceValueUsed is true."
	childVisited := visitedSelectors copyWith: sel.
	childChecked := alreadyChecked or: [ effectiveMode == #checked ].
	childModes := self
		              childSelectorModesForHelperAst: helperAst
		              parentModes: selectorModes
		              visited: childVisited
		              errorNode: aMessageNode.
	hasError ifTrue: [ ^ nil ].

	(depth + 1) < self class maxInlineDepth
		ifTrue: [
			| helperSeq rewrittenSeq childLocals |
			childLocals := enclosingLocals copy.
			argTempNames do: [ :n | childLocals add: n asSymbol ].
			tempNames do: [ :n | childLocals add: n asSymbol ].
			helperSeq := self sequenceNode: bodyStmts.
			rewrittenSeq := self
				                rewriteSequence: helperSeq
				                selectorModes: childModes
				                depth: depth + 1
				                visited: childVisited
				                alreadyCheckedExactClass: childChecked
				                enclosingLocals: childLocals
				                sequenceValueUsed: true
				                hoistTarget: hoistTarget.
			hasError ifTrue: [ ^ nil ].
			rewrittenSeq temporaryNames do: [ :extraT |
				(tempNames includes: extraT) ifFalse: [ tempNames add: extraT ] ].
			bodyStmts := rewrittenSeq statements asOrderedCollection ]
		ifFalse: [
			"At max depth: still reject any cyclic self-send back to an ancestor"
			self
				validateNoCycleInNodes: bodyStmts
				visited: childVisited
				errorNode: aMessageNode.
			hasError ifTrue: [ ^ nil ] ].

	"7. Explicitly reset every helper local temp to nil at start of inlined copy"
	initStmts := tempNames collect: [ :tn |
		             self assign: tn value: (self literalNode: nil) ].
	inlinedStmts := OrderedCollection new.
	inlinedStmts addAll: initStmts.
	inlinedStmts addAll: bodyStmts.

	"In statement-only context, drop a trailing bare `self` (implicit return value)"
	(valueUsed not and: [
		 inlinedStmts size > 1 and: [ self isSelfVariableNode: inlinedStmts last ] ])
		ifTrue: [ inlinedStmts removeLast ].

	"8. Evaluate arguments left-to-right exactly once"
	argAssignStmts := OrderedCollection new.
	(1 to: rewrittenArgs size) do: [ :idx |
		argAssignStmts add:
			(self assign: (argTempNames at: idx) value: (rewrittenArgs at: idx)) ].

	"9. Build #checked guard or direct #unchecked expansion.
	Hoist temps to the innermost enclosing real scope (method body or enclosing non-inlined closure body) when the inlined body has no escaping closure so loops avoid redundant per-iteration block-temp nil-initializations while real closures stay re-entrant and thread-safe."
	(effectiveMode == #checked and: [ alreadyChecked not ])
		ifTrue: [
			| exactClassCheck fallbackArgs fallbackMsg trueBlock guardMsg hasEscaping localBlockTemps |
			hasEscaping := inlinedStmts anySatisfy: [ :s | self containsNonInlinedBlockIn: s ].
			localBlockTemps := hasEscaping
				                   ifTrue: [ tempNames ]
				                   ifFalse: [
					                   hoistTarget addAll: tempNames.
					                   #(  ) ].
			exactClassCheck := self
				                   message: (self message: self selfNode selector: #class arguments: #(  ))
				                   selector: #==
				                   arguments: {
						                   self
							                   behaviorReferenceNodeFor: definingClass
							                   shadowedNames: localShadowNames }.
			fallbackArgs := argTempNames collect: [ :tn | self varNode: tn ].
			fallbackMsg := self message: self selfNode selector: sel arguments: fallbackArgs.
			trueBlock := self blockNode: (self
					              sequenceNodeTemporaries: (localBlockTemps collect: [ :tn | self varNode: tn ])
					              statements: inlinedStmts).
			guardMsg := self
				            message: exactClassCheck
				            selector: #ifTrue:ifFalse:
				            arguments: {
						            trueBlock.
						            self blockNode: (self sequenceNode: { fallbackMsg }) }.
			setupStmts := argAssignStmts.
			resultExpr := guardMsg.
			temps := hasEscaping
				         ifTrue: [ argTempNames asOrderedCollection ]
				         ifFalse: [
					         hoistTarget addAll: argTempNames.
					         OrderedCollection new ] ]
		ifFalse: [
			| hasEscaping |
			hasEscaping := inlinedStmts anySatisfy: [ :s | self containsNonInlinedBlockIn: s ].
			setupStmts := OrderedCollection new.
			setupStmts addAll: argAssignStmts.
			setupStmts addAll: inlinedStmts allButLast.
			resultExpr := inlinedStmts last.
			temps := OrderedCollection new.
			hasEscaping
				ifTrue: [
					temps addAll: argTempNames.
					temps addAll: tempNames ]
				ifFalse: [
					hoistTarget addAll: argTempNames.
					hoistTarget addAll: tempNames ] ].

	"10. Stamp call site source interval on all synthesized/cloned nodes while preserving original argument intervals"
	setupStmts do: [ :s |
		self stampSourceInterval: callInterval on: s preserving: preservedNodes ].
	self stampSourceInterval: callInterval on: resultExpr preserving: preservedNodes.

	inlinedCount := inlinedCount + 1.
	Dictionary new
		  at: #setup put: setupStmts;
		  at: #result put: resultExpr;
		  at: #temps put: temps;
		  at: #interval put: callInterval;
		  yourself ] ensure: [ activeErrorNode := prevErrorNode ]
]

{ #category : 'transforming' }
LLVMInlineSelfPlugin >> childSelectorModesForHelperAst: helperAst parentModes: parentModes visited: visitedSelectors errorNode: errorNode [
	"Merge parent active inline selectors with any <llvmInlineSelf:> pragma declared on helperAst itself"

	| childModes helperSpec helperSelectors helperMode |
	childModes := parentModes copy.
	helperSpec := self parsePragmaSpecFrom: helperAst errorNode: errorNode.
	hasError ifTrue: [ ^ childModes ].
	helperSpec ifNil: [ ^ childModes ].
	helperSelectors := helperSpec at: #selectors.
	helperMode := helperSpec at: #mode.
	helperSelectors do: [ :hSel |
		(visitedSelectors includes: hSel) ifTrue: [
			self
				signalError: 'Cyclic <llvmInlineSelf:> involving #' , hSel
				on: errorNode.
			^ childModes ].
		"Validate helper selector exists and check #unchecked subclass overrides"
		(self
			 validateSelectorExistenceAndOverrides: hSel
			 mode: helperMode
			 errorNode: errorNode) ifFalse: [ ^ childModes ].
		recordedHelpers add: hSel.
		(childModes includesKey: hSel) ifFalse: [
			childModes at: hSel put: helperMode ] ].
	^ childModes
]

{ #category : 'transforming' }
LLVMInlineSelfPlugin >> expandCallSiteAsExpression: aMessageNode selectorModes: selectorModes depth: depth visited: visitedSelectors alreadyCheckedExactClass: alreadyChecked enclosingLocals: enclosingLocals hoistTarget: hoistTarget [
	"Expand `self helper: ...` in a general expression position.
	If single-expression with no extra temps, answer it directly; otherwise wrap in `true ifTrue: [ | temps... | setup... result ]` which Opal inlines with zero closure allocation."

	| expanded setup result temps interval wrapper |
	expanded := self
		            expandCallSite: aMessageNode
		            selectorModes: selectorModes
		            depth: depth
		            visited: visitedSelectors
		            alreadyCheckedExactClass: alreadyChecked
		            enclosingLocals: enclosingLocals
		            valueUsed: true
		            hoistTarget: hoistTarget.
	expanded ifNil: [ ^ aMessageNode ].
	setup := expanded at: #setup.
	result := expanded at: #result.
	temps := expanded at: #temps.
	interval := expanded at: #interval.
	(setup isEmpty and: [ temps isEmpty ]) ifTrue: [ ^ result ].
	wrapper := self
		           message: (self literalNode: true)
		           selector: #ifTrue:
		           arguments: {
				           self blockNode: (self
						            sequenceNodeTemporaries: (temps collect: [ :tn | self varNode: tn ])
						            statements: (setup copyWith: result)) }.
	self
		stampSourceInterval: interval
		on: wrapper receiver
		preserving: IdentitySet new.
	wrapper keywordsPositions: { interval first }.
	(wrapper respondsTo: #addParenthesis:) ifTrue: [
		wrapper addParenthesis: interval ].
	(wrapper arguments first respondsTo: #addParenthesis:) ifTrue: [
		wrapper arguments first addParenthesis: interval ].
	wrapper arguments first body temporaries do: [ :t |
		self stampSourceInterval: interval on: t preserving: IdentitySet new ].
	^ wrapper
]

{ #category : 'private' }
LLVMInlineSelfPlugin >> freshTempName: aPrefix [

	| candidate index |
	candidate := aPrefix asSymbol.
	index := 1.
	[ usedNames includes: candidate ] whileTrue: [
		index := index + 1.
		candidate := (aPrefix , '_' , index printString) asSymbol ].
	usedNames add: candidate.
	^ candidate asString
]

{ #category : 'testing' }
LLVMInlineSelfPlugin >> isEligibleSelfSend: aNode in: selectorModes [

	^ aNode isMessage and: [
		  (self isSelfVariableNode: aNode receiver) and: [
			  (selectorModes includesKey: aNode selector) and: [
				  aNode arguments size = aNode selector numArgs ] ] ]
]

{ #category : 'testing' }
LLVMInlineSelfPlugin >> isInlinedLoopBlockArg: arg at: idx in: aMessageNode [
	"Assuming isInlinedLoopMessage: aMessageNode holds, answer whether arg at idx is an Opal-inlined loop body block"

	| sel |
	arg isBlock ifFalse: [ ^ false ].
	sel := aMessageNode selector.
	((#( #whileTrue: #whileFalse: #timesRepeat: ) includes: sel) and: [ idx = 1 ]) ifTrue: [ ^ true ].
	(sel == #to:do: and: [ idx = 2 ]) ifTrue: [ ^ true ].
	(sel == #to:by:do: and: [ idx = 3 ]) ifTrue: [ ^ true ].
	^ false
]

{ #category : 'testing' }
LLVMInlineSelfPlugin >> isInlinedLoopMessage: aMessageNode [
	"Answer true iff aMessageNode matches Opal's structural rules for an inlined loop message"

	| sel args |
	aMessageNode isCascaded ifTrue: [ ^ false ].
	sel := aMessageNode selector.
	args := aMessageNode arguments.
	(#( #whileTrue #whileFalse #repeat ) includes: sel) ifTrue: [
		^ aMessageNode receiver isBlock and: [
			  aMessageNode receiver arguments isEmpty and: [ args isEmpty ] ] ].
	(#( #whileTrue: #whileFalse: ) includes: sel) ifTrue: [
		^ aMessageNode receiver isBlock and: [
			  aMessageNode receiver arguments isEmpty and: [
				  args size = 1 and: [ args first isBlock and: [ args first arguments isEmpty ] ] ] ] ].
	sel == #to:do: ifTrue: [
		^ aMessageNode receiver isBlock not and: [
			  args size = 2 and: [
				  args second isBlock and: [
					  args second arguments size = 1 and: [
						  (args first isVariable and: [
							   self block: args second assignsToVariableNamed: args first name ]) not ] ] ] ] ].
	sel == #to:by:do: ifTrue: [
		^ aMessageNode receiver isBlock not and: [
			  args size = 3 and: [
				  args third isBlock and: [
					  args third arguments size = 1 and: [
						  args second isLiteralNode and: [
							  args second value isNumber and: [
								  args second value ~= 0 and: [
									  (args first isVariable and: [
										   self block: args third assignsToVariableNamed: args first name ]) not ] ] ] ] ] ] ] ].
	sel == #timesRepeat: ifTrue: [
		^ aMessageNode receiver isBlock not and: [
			  args size = 1 and: [ args first isBlock and: [ args first arguments isEmpty ] ] ] ].
	^ false
]

{ #category : 'testing' }
LLVMInlineSelfPlugin >> isInlinedLoopReceiverIn: aMessageNode [
	"Assuming isInlinedLoopMessage: aMessageNode holds, answer whether receiver is an Opal-inlined loop block"

	^ #( #whileTrue #whileFalse #whileTrue: #whileFalse: #repeat ) includes: aMessageNode selector
]

{ #category : 'testing' }
LLVMInlineSelfPlugin >> isSelfVariableNode: aNode [

	^ aNode isVariable and: [ aNode name = #self ]
]

{ #category : 'testing' }
LLVMInlineSelfPlugin >> isSingleShotConditionalMessage: aNode [

	| sel args |
	aNode isMessage ifFalse: [ ^ false ].
	aNode isCascaded ifTrue: [ ^ false ].
	aNode receiver isBlock ifTrue: [ ^ false ].
	sel := aNode selector.
	args := aNode arguments.
	(#( #ifTrue: #ifFalse: #ifNil: ) includes: sel) ifTrue: [
		^ args size = 1 and: [ args first isBlock and: [ args first arguments isEmpty ] ] ].
	sel == #ifNotNil: ifTrue: [
		^ args size = 1 and: [ args first isBlock and: [ args first arguments size <= 1 ] ] ].
	(#( #ifTrue:ifFalse: #ifFalse:ifTrue: ) includes: sel) ifTrue: [
		^ args size = 2 and: [
			  args first isBlock and: [
				  args first arguments isEmpty and: [
					  args second isBlock and: [ args second arguments isEmpty ] ] ] ] ].
	sel == #ifNil:ifNotNil: ifTrue: [
		^ args size = 2 and: [
			  args first isBlock and: [
				  args first arguments isEmpty and: [
					  args second isBlock and: [ args second arguments size <= 1 ] ] ] ] ].
	sel == #ifNotNil:ifNil: ifTrue: [
		^ args size = 2 and: [
			  args first isBlock and: [
				  args first arguments size <= 1 and: [
					  args second isBlock and: [ args second arguments isEmpty ] ] ] ] ].
	^ false
]

{ #category : 'analysis' }
LLVMInlineSelfPlugin >> isInlinedConditionalBlockArg: arg at: idx in: aMessageNode [
	"Answer true iff arg at index idx is a literal block inlined by Opal for a single-shot conditional or boolean short-circuit message (requiring ALL block arguments of the message to satisfy Opal's inlining conditions)"

	| sel args |
	arg isBlock ifFalse: [ ^ false ].
	aMessageNode isCascaded ifTrue: [ ^ false ].
	aMessageNode receiver isBlock ifTrue: [ ^ false ].
	sel := aMessageNode selector.
	args := aMessageNode arguments.
	(#( #ifTrue: #ifFalse: #ifNil: #and: #or: ) includes: sel) ifTrue: [
		^ args size = 1 and: [ idx = 1 and: [ arg arguments isEmpty ] ] ].
	sel == #ifNotNil: ifTrue: [
		^ args size = 1 and: [ idx = 1 and: [ arg arguments size <= 1 ] ] ].
	(#( #ifTrue:ifFalse: #ifFalse:ifTrue: ) includes: sel) ifTrue: [
		^ args size = 2 and: [
			  (idx = 1 or: [ idx = 2 ]) and: [
				  args first isBlock and: [
					  args first arguments isEmpty and: [
						  args second isBlock and: [ args second arguments isEmpty ] ] ] ] ] ].
	sel == #ifNil:ifNotNil: ifTrue: [
		^ args size = 2 and: [
			  (idx = 1 or: [ idx = 2 ]) and: [
				  args first isBlock and: [
					  args first arguments isEmpty and: [
						  args second isBlock and: [ args second arguments size <= 1 ] ] ] ] ] ].
	sel == #ifNotNil:ifNil: ifTrue: [
		^ args size = 2 and: [
			  (idx = 1 or: [ idx = 2 ]) and: [
				  args first isBlock and: [
					  args first arguments size <= 1 and: [
						  args second isBlock and: [ args second arguments isEmpty ] ] ] ] ] ].
	^ false
]

{ #category : 'analysis' }
LLVMInlineSelfPlugin >> parseAndValidateHelper: helperMethod selector: sel mode: effectiveMode visited: visitedSelectors enclosingLocals: enclosingLocals errorNode: errorNode [
	"Parse helperMethod from source and verify all compile-time safety invariants. Answer the parsed MethodNode, or nil after signaling an Opal error notice."

	| helperAst helperClass |
	(visitedSelectors includes: sel) ifTrue: [
		self signalError: 'Cyclic <llvmInlineSelf:> involving #' , sel on: errorNode.
		^ nil ].
	(helperMethod isPrimitive and: [ helperMethod isQuick not ]) ifTrue: [
		self signalError: 'Cannot inline primitive method #' , sel on: errorNode.
		^ nil ].
	helperMethod hasSourceCode ifFalse: [
		self signalError: 'Cannot inline #' , sel , ': helper has no source code' on: errorNode.
		^ nil ].

	helperAst := self parserClass parseMethod: helperMethod sourceCode.
	helperAst isPrimitive ifTrue: [
		self signalError: 'Cannot inline primitive method #' , sel on: errorNode.
		^ nil ].
	(self containsThisContextIn: helperAst) ifTrue: [
		self signalError: 'Cannot inline #' , sel , ': helper references thisContext' on: errorNode.
		^ nil ].
	(self containsSuperIn: helperAst) ifTrue: [
		self signalError: 'Cannot inline #' , sel , ': helper sends to super' on: errorNode.
		^ nil ].
	(self pragmasNamedAnyOf: LLVMTailRecursionPlugin pragmaSelectors in: helperAst) isEmpty ifFalse: [
		self signalError: 'Cannot inline #' , sel , ': helper has <llvmTailRecursive>' on: errorNode.
		^ nil ].
	"The plugins that give these two pragmas their meaning transform the caller after me, and only if the caller has the pragma too"
	(self pragmasNamedAnyOf: LLVMGeneratorPlugin pragmaSelectors in: helperAst) isEmpty ifFalse: [
		self signalError: 'Cannot inline #' , sel , ': helper has <llvmGenerator>' on: errorNode.
		^ nil ].
	((self pragmasNamedAnyOf: LLVMCallCCPlugin pragmaSelectors in: helperAst) isEmpty not and: [
		 (self pragmasNamedAnyOf: LLVMCallCCPlugin pragmaSelectors in: ast) isEmpty ]) ifTrue: [
		self signalError: 'Cannot inline #' , sel , ': helper has <llvmCallCC> and the caller does not' on: errorNode.
		^ nil ].

	"Check direct or indirect cycle back to caller / ancestor selectors"
	(self validateNoCycleInNodes: helperAst body statements visited: (visitedSelectors copyWith: sel) errorNode: errorNode)
		ifFalse: [ ^ nil ].

	"Check non-local returns (in non-inlined blocks) and returns inside inlined loops"
	(self
		 validateReturnsIn: helperAst body
		 helperSelector: sel
		 inLoop: false
		 inNonInlinedBlock: false
		 errorNode: errorNode) ifFalse: [ ^ nil ].

	"Check non-local variable binding compatibility between helperClass and definingClass (and caller local shadowing)"
	helperClass := helperMethod methodClass.
	(self
		 validateBindingsIn: helperAst
		 helperClass: helperClass
		 helperSelector: sel
		 enclosingLocals: enclosingLocals
		 errorNode: errorNode) ifFalse: [ ^ nil ].

	^ helperAst
]

{ #category : 'analysis' }
LLVMInlineSelfPlugin >> containsSuperIn: aNode [

	aNode nodesDo: [ :node |
		(node isVariable and: [ node name = #super ]) ifTrue: [ ^ true ] ].
	^ false
]

{ #category : 'analysis' }
LLVMInlineSelfPlugin >> parsePragmaSpecFrom: aMethodNode errorNode: overrideErrorNode [
	"Parse and validate <llvmInlineSelf:> / <llvmInlineSelf:mode:> on aMethodNode.
	Answer nil if absent (or on error, after signaling an error notice), or a Dictionary with #pragma, #selectors, #mode."

	| matching pragma listNode rawList seen mode |
	matching := self pragmasNamedAnyOf: self class pragmaSelectors in: aMethodNode.
	matching isEmpty ifTrue: [ ^ nil ].
	matching size > 1 ifTrue: [
		self
			signalError: 'Duplicate <llvmInlineSelf:> pragma'
			on: (overrideErrorNode ifNil: [ matching second ]).
		^ nil ].
	pragma := matching first.
	listNode := pragma arguments first.
	(listNode isLiteralArray and: [ listNode value class == Array ]) ifFalse: [
		self
			signalError: '<llvmInlineSelf:> selector list must be a non-empty literal Array of Symbols, got ' , listNode formattedCode
			on: (overrideErrorNode ifNil: [ pragma ]).
		^ nil ].
	rawList := listNode value.
	rawList isEmpty ifTrue: [
		self
			signalError: '<llvmInlineSelf:> selector list must not be empty'
			on: (overrideErrorNode ifNil: [ pragma ]).
		^ nil ].
	seen := IdentitySet new.
	rawList do: [ :each |
		each isSymbol ifFalse: [
			self
				signalError: '<llvmInlineSelf:> selector list must contain only Symbols, got ' , each printString
				on: (overrideErrorNode ifNil: [ pragma ]).
			^ nil ].
		(seen includes: each) ifTrue: [
			self
				signalError: 'Duplicate selector #' , each , ' in <llvmInlineSelf:>'
				on: (overrideErrorNode ifNil: [ pragma ]).
			^ nil ].
		seen add: each ].

	mode := #checked.
	pragma selector == #llvmInlineSelf:mode: ifTrue: [
		| modeNode rawMode |
		modeNode := pragma arguments second.
		rawMode := modeNode isLiteralNode
			           ifTrue: [ modeNode value ]
			           ifFalse: [ nil ].
		(self class validModes identityIncludes: rawMode) ifFalse: [
			self
				signalError: 'Invalid <llvmInlineSelf:mode:> mode: expected #checked or #unchecked, got ' , modeNode formattedCode
				on: (overrideErrorNode ifNil: [ pragma ]).
			^ nil ].
		mode := rawMode ].

	^ Dictionary new
		  at: #pragma put: pragma;
		  at: #selectors put: rawList;
		  at: #mode put: mode;
		  yourself
]

{ #category : 'ast nodes' }
LLVMInlineSelfPlugin >> parserClass [

	^ Smalltalk globals
		  at: #OCParser
		  ifAbsent: [ Smalltalk globals at: #RBParser ]
]

{ #category : 'ast building' }
LLVMInlineSelfPlugin >> rebuildBlock: aBlockNode withStatements: aStatementCollection [

	^ self blockNodeClass
		  arguments: (aBlockNode arguments collect: [ :a | a copy ])
		  body: (self
				   sequenceNodeTemporaries: (aBlockNode body temporaries collect: [ :t | t copy ])
				   statements: aStatementCollection)
]

{ #category : 'transforming' }
LLVMInlineSelfPlugin >> renameVariablesIn: aNode withMap: renameMap siteIndex: k [
	"In-place rename helper arguments, helper temporaries, and inner block arguments/temporaries inside a cloned helper AST subtree"

	aNode isVariable ifTrue: [
		renameMap
			at: aNode name asSymbol
			ifPresent: [ :mapped | aNode name: mapped ].
		^ self ].
	aNode isBlock ifTrue: [
		| innerMap |
		innerMap := renameMap copy.
		aNode arguments do: [ :bArg |
			| fresh |
			fresh := self freshTempName: '__inl' , k printString , '_' , bArg name.
			innerMap at: bArg name asSymbol put: fresh.
			bArg name: fresh ].
		aNode body temporaries do: [ :bTemp |
			| fresh |
			fresh := self freshTempName: '__inl' , k printString , '_' , bTemp name.
			innerMap at: bTemp name asSymbol put: fresh.
			bTemp name: fresh ].
		aNode body statements do: [ :stmt |
			self renameVariablesIn: stmt withMap: innerMap siteIndex: k ].
		^ self ].
	aNode isSequence ifTrue: [
		| innerMap |
		innerMap := renameMap copy.
		aNode temporaries do: [ :sTemp |
			| fresh |
			fresh := self freshTempName: '__inl' , k printString , '_' , sTemp name.
			innerMap at: sTemp name asSymbol put: fresh.
			sTemp name: fresh ].
		aNode statements do: [ :stmt |
			self renameVariablesIn: stmt withMap: innerMap siteIndex: k ].
		^ self ].
	aNode children do: [ :child |
		self renameVariablesIn: child withMap: renameMap siteIndex: k ]
]

{ #category : 'transforming' }
LLVMInlineSelfPlugin >> rewriteBlockNode: aBlockNode isInlined: isInlined selectorModes: selectorModes depth: depth visited: visitedSelectors alreadyCheckedExactClass: alreadyChecked enclosingLocals: enclosingLocals hoistTarget: hoistTarget [
	"Rewrite aBlockNode's body.
	For Opal-inlined blocks (ifTrue:/whileTrue:/to:do:/etc.), keep the enclosing hoistTarget so loops hoist temps out of the loop body.
	For real (non-inlined) closures, allocate a fresh hoistTarget and declare hoisted temps directly in the closure's own body so recursive or concurrently forked activations never share a temp vector."

	| blockLocals targetTemps newBody |
	hasError ifTrue: [ ^ aBlockNode ].
	blockLocals := enclosingLocals copy.
	aBlockNode argumentNames do: [ :n | blockLocals add: n asSymbol ].
	targetTemps := isInlined
		               ifTrue: [ hoistTarget ]
		               ifFalse: [ OrderedCollection new ].
	newBody := self
		           rewriteSequence: aBlockNode body
		           selectorModes: selectorModes
		           depth: depth
		           visited: visitedSelectors
		           alreadyCheckedExactClass: alreadyChecked
		           enclosingLocals: blockLocals
		           sequenceValueUsed: true
		           hoistTarget: targetTemps.
	isInlined ifFalse: [
		self appendHoistedTemps: targetTemps toSequence: newBody ].
	aBlockNode body: newBody.
	^ aBlockNode
]

{ #category : 'transforming' }
LLVMInlineSelfPlugin >> rewriteExpression: aNode selectorModes: selectorModes depth: depth visited: visitedSelectors alreadyCheckedExactClass: alreadyChecked enclosingLocals: enclosingLocals hoistTarget: hoistTarget [

	hasError ifTrue: [ ^ aNode ].
	aNode isMessage ifTrue: [
		| recvWasBlock argWasBlock args inlineAllowed isInlinedLoop recvIsInlined inlinedArgFlags |
		(self isEligibleSelfSend: aNode in: selectorModes) ifTrue: [
			^ self
				  expandCallSiteAsExpression: aNode
				  selectorModes: selectorModes
				  depth: depth
				  visited: visitedSelectors
				  alreadyCheckedExactClass: alreadyChecked
				  enclosingLocals: enclosingLocals
				  hoistTarget: hoistTarget ].
		recvWasBlock := aNode receiver isBlock.
		args := aNode arguments asOrderedCollection.
		argWasBlock := args collect: #isBlock.
		recvWasBlock ifFalse: [
			aNode receiver: (self
					 rewriteExpression: aNode receiver
					 selectorModes: selectorModes
					 depth: depth
					 visited: visitedSelectors
					 alreadyCheckedExactClass: alreadyChecked
					 enclosingLocals: enclosingLocals
					 hoistTarget: hoistTarget) ].
		args withIndexDo: [ :arg :idx |
			(argWasBlock at: idx) ifFalse: [
				args
					at: idx
					put: (self
							 rewriteExpression: arg
							 selectorModes: selectorModes
							 depth: depth
							 visited: visitedSelectors
							 alreadyCheckedExactClass: alreadyChecked
							 enclosingLocals: enclosingLocals
							 hoistTarget: hoistTarget) ] ].
		aNode arguments: args.
		hasError ifTrue: [ ^ aNode ].
		inlineAllowed := ast compilationContext isNil or: [
			                 ast compilationContext optionInlineNone not ].
		isInlinedLoop := inlineAllowed and: [ self isInlinedLoopMessage: aNode ].
		recvIsInlined := recvWasBlock and: [
			                 isInlinedLoop and: [ self isInlinedLoopReceiverIn: aNode ] ].
		inlinedArgFlags := args withIndexCollect: [ :arg :idx |
			                   (argWasBlock at: idx) and: [
				                   inlineAllowed and: [
					                   (isInlinedLoop and: [ self isInlinedLoopBlockArg: arg at: idx in: aNode ])
						                   or: [ self isInlinedConditionalBlockArg: arg at: idx in: aNode ] ] ] ].
		recvWasBlock ifTrue: [
			aNode receiver: (self
					 rewriteBlockNode: aNode receiver
					 isInlined: recvIsInlined
					 selectorModes: selectorModes
					 depth: depth
					 visited: visitedSelectors
					 alreadyCheckedExactClass: alreadyChecked
					 enclosingLocals: enclosingLocals
					 hoistTarget: hoistTarget) ].
		args withIndexDo: [ :arg :idx |
			(argWasBlock at: idx) ifTrue: [
				args
					at: idx
					put: (self
							 rewriteBlockNode: arg
							 isInlined: (inlinedArgFlags at: idx)
							 selectorModes: selectorModes
							 depth: depth
							 visited: visitedSelectors
							 alreadyCheckedExactClass: alreadyChecked
							 enclosingLocals: enclosingLocals
							 hoistTarget: hoistTarget) ] ].
		aNode arguments: args.
		^ aNode ].

	aNode isCascade ifTrue: [
		| newRecv |
		((self isSelfVariableNode: aNode receiver) and: [
			 aNode messages anySatisfy: [ :m | selectorModes includesKey: m selector ] ])
			ifTrue: [
				self
					signalError: 'Cannot inline self-send in a cascade; split the cascade into separate statements'
					on: aNode.
				^ aNode ].
		newRecv := self
			           rewriteExpression: aNode receiver
			           selectorModes: selectorModes
			           depth: depth
			           visited: visitedSelectors
			           alreadyCheckedExactClass: alreadyChecked
			           enclosingLocals: enclosingLocals
			           hoistTarget: hoistTarget.
		aNode messages do: [ :msg |
			msg receiver: newRecv.
			msg arguments: (msg arguments collect: [ :arg |
					 self
						 rewriteExpression: arg
						 selectorModes: selectorModes
						 depth: depth
						 visited: visitedSelectors
						 alreadyCheckedExactClass: alreadyChecked
						 enclosingLocals: enclosingLocals
						 hoistTarget: hoistTarget ]) asOrderedCollection ].
		^ aNode ].

	aNode isBlock ifTrue: [
		^ self
			  rewriteBlockNode: aNode
			  isInlined: false
			  selectorModes: selectorModes
			  depth: depth
			  visited: visitedSelectors
			  alreadyCheckedExactClass: alreadyChecked
			  enclosingLocals: enclosingLocals
			  hoistTarget: hoistTarget ].

	aNode isAssignment ifTrue: [
		aNode value: (self
				 rewriteExpression: aNode value
				 selectorModes: selectorModes
				 depth: depth
				 visited: visitedSelectors
				 alreadyCheckedExactClass: alreadyChecked
				 enclosingLocals: enclosingLocals
				 hoistTarget: hoistTarget).
		^ aNode ].

	aNode isReturn ifTrue: [
		aNode value: (self
				 rewriteExpression: aNode value
				 selectorModes: selectorModes
				 depth: depth
				 visited: visitedSelectors
				 alreadyCheckedExactClass: alreadyChecked
				 enclosingLocals: enclosingLocals
				 hoistTarget: hoistTarget).
		^ aNode ].

	aNode isDynamicArray ifTrue: [
		aNode statements: (aNode statements collect: [ :s |
				 self
					 rewriteExpression: s
					 selectorModes: selectorModes
					 depth: depth
					 visited: visitedSelectors
					 alreadyCheckedExactClass: alreadyChecked
					 enclosingLocals: enclosingLocals
					 hoistTarget: hoistTarget ]) asOrderedCollection.
		^ aNode ].

	aNode isSequence ifTrue: [
		^ self
			  rewriteSequence: aNode
			  selectorModes: selectorModes
			  depth: depth
			  visited: visitedSelectors
			  alreadyCheckedExactClass: alreadyChecked
			  enclosingLocals: enclosingLocals
			  sequenceValueUsed: true
			  hoistTarget: hoistTarget ].

	^ aNode
]

{ #category : 'transforming' }
LLVMInlineSelfPlugin >> rewriteSequence: aSequenceNode selectorModes: selectorModes depth: depth visited: visitedSelectors alreadyCheckedExactClass: alreadyChecked enclosingLocals: enclosingLocals sequenceValueUsed: sequenceValueUsed hoistTarget: hoistTarget [

	| innerLocals extraTemps newStmts stmts allTemps |
	innerLocals := enclosingLocals copy.
	aSequenceNode temporaryNames do: [ :n | innerLocals add: n asSymbol ].
	extraTemps := OrderedCollection new.
	newStmts := OrderedCollection new.
	stmts := aSequenceNode statements.

	stmts withIndexDo: [ :stmt :idx |
		hasError
			ifTrue: [ newStmts add: stmt ]
			ifFalse: [
				(self isEligibleSelfSend: stmt in: selectorModes)
					ifTrue: [
						| expanded stmtValueUsed |
						stmtValueUsed := sequenceValueUsed and: [ idx = stmts size ].
						expanded := self
							            expandCallSite: stmt
							            selectorModes: selectorModes
							            depth: depth
							            visited: visitedSelectors
							            alreadyCheckedExactClass: alreadyChecked
							            enclosingLocals: innerLocals
							            valueUsed: stmtValueUsed
							            hoistTarget: hoistTarget.
						expanded
							ifNil: [ newStmts add: stmt ]
							ifNotNil: [
								extraTemps addAll: (expanded at: #temps).
								newStmts addAll: (expanded at: #setup).
								newStmts add: (expanded at: #result) ] ]
					ifFalse: [
						(stmt isReturn and: [ self isEligibleSelfSend: stmt value in: selectorModes ])
							ifTrue: [
								| expanded retNode |
								expanded := self
									            expandCallSite: stmt value
									            selectorModes: selectorModes
									            depth: depth
									            visited: visitedSelectors
									            alreadyCheckedExactClass: alreadyChecked
									            enclosingLocals: innerLocals
									            valueUsed: true
									            hoistTarget: hoistTarget.
								expanded
									ifNil: [ newStmts add: stmt ]
									ifNotNil: [
										extraTemps addAll: (expanded at: #temps).
										newStmts addAll: (expanded at: #setup).
										retNode := self returnNode: (expanded at: #result).
										retNode start: stmt start.
										newStmts add: retNode ] ]
							ifFalse: [
								(stmt isAssignment and: [ self isEligibleSelfSend: stmt value in: selectorModes ])
									ifTrue: [
										| expanded assignNode |
										expanded := self
											            expandCallSite: stmt value
											            selectorModes: selectorModes
											            depth: depth
											            visited: visitedSelectors
											            alreadyCheckedExactClass: alreadyChecked
											            enclosingLocals: innerLocals
											            valueUsed: true
											            hoistTarget: hoistTarget.
										expanded
											ifNil: [ newStmts add: stmt ]
											ifNotNil: [
												extraTemps addAll: (expanded at: #temps).
												newStmts addAll: (expanded at: #setup).
												assignNode := self assign: stmt variable name value: (expanded at: #result).
												assignNode variable start: stmt variable start.
												(assignNode respondsTo: #addParenthesis:) ifTrue: [
													assignNode addParenthesis: stmt sourceInterval ].
												newStmts add: assignNode ] ]
									ifFalse: [
										newStmts add: (self
												 rewriteExpression: stmt
												 selectorModes: selectorModes
												 depth: depth
												 visited: visitedSelectors
												 alreadyCheckedExactClass: alreadyChecked
												 enclosingLocals: innerLocals
												 hoistTarget: hoistTarget) ] ] ] ] ].

	allTemps := aSequenceNode temporaries asOrderedCollection.
	extraTemps do: [ :tn |
		allTemps add: (self varNode: tn) ].
	aSequenceNode temporaries: allTemps.
	aSequenceNode statements: newStmts.
	^ aSequenceNode
]

{ #category : 'analysis' }
LLVMInlineSelfPlugin >> sequenceAlwaysReturns: aSequenceNode [
	"Answer true if every control-flow path through aSequenceNode executes an explicit `^` return"

	aSequenceNode statements do: [ :stmt |
		stmt isReturn ifTrue: [ ^ true ].
		(self isSingleShotConditionalMessage: stmt) ifTrue: [
			stmt arguments size = 2 ifTrue: [
				((self sequenceAlwaysReturns: stmt arguments first body) and: [
					 self sequenceAlwaysReturns: stmt arguments second body ])
					ifTrue: [ ^ true ] ] ] ].
	^ false
]

{ #category : 'error handling' }
LLVMInlineSelfPlugin >> signalError: aMessageString on: aProgramNode [

	hasError := true.
	self
		signalCompileError: aMessageString
		on: (activeErrorNode ifNil: [ aProgramNode ])
]

{ #category : 'ast building' }
LLVMInlineSelfPlugin >> stampSourceInterval: anInterval on: aNode preserving: preservedSet [
	"Set the source interval of all newly created/cloned AST nodes to the call site's source interval, leaving original caller argument subtrees untouched"

	(aNode isNil or: [ preservedSet includes: aNode ]) ifTrue: [ ^ self ].
	aNode isSequence ifTrue: [
		aNode leftBar: nil.
		aNode periods: #(  ).
		aNode temporaries do: [ :t |
			self stampSourceInterval: anInterval on: t preserving: preservedSet ].
		aNode statements do: [ :s |
			self stampSourceInterval: anInterval on: s preserving: preservedSet ].
		^ self ].
	aNode isReturn ifTrue: [
		aNode start: anInterval first.
		self stampSourceInterval: anInterval on: aNode value preserving: preservedSet.
		^ self ].
	aNode isVariable ifTrue: [
		aNode start: anInterval first ].
	aNode isMessage ifTrue: [
		aNode keywordsPositions:
			(Array new: (aNode selector numArgs max: 1) withAll: anInterval first) ].
	(aNode respondsTo: #addParenthesis:) ifTrue: [
		aNode addParenthesis: anInterval ].
	aNode children do: [ :child |
		self stampSourceInterval: anInterval on: child preserving: preservedSet ]
]

{ #category : 'testing' }
LLVMInlineSelfPlugin >> isCompilingMethod [
	"Answer true iff this AST transform is executing inside an active method compilation (OpalCompiler>>#compile / #compileOrFail / #doCompile / #generateMethod / #install), rather than a parse-only AST query such as CompiledMethod>>#parseTree, OCASTCache / RFReflectivityASTCacheStrategy class>>#handleMethodModified:, OpalCompiler>>#format, or live syntax highlighting.
	Parse-only queries still receive the inlined AST (preserving bytecode-to-AST source mapping), but must never mutate the global helper-to-caller dependency registry."

	| ctx frame |
	ctx := ast compilationContext.
	frame := thisContext sender.
	[ frame notNil ] whileTrue: [
		| recv |
		recv := frame receiver.
		((recv respondsTo: #compilationContext) and: [
			 (ctx isNil or: [ recv compilationContext == ctx ]) and: [
				 #( #compile #compile: #compileOrFail #doCompile #generateIR #generateMethod #install #install: )
					 includes: frame method selector ] ])
			ifTrue: [ ^ true ].
		frame := frame sender ].
	^ false
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin >> registerPendingDependenciesFor: aSelectorCollection [
	"When a caller references a helper selector that is not yet defined (e.g. during alphabetical Monticello/Tonel package loading under permitFaulty: true), register a pending dependency while the plugin is active so MethodAdded automatically recompiles the caller once the helper loads.
	Do not overwrite an existing installed method's dependency registration when a strict compile (permitFaulty = false) fails validation or during a parse-only AST query."

	| pending |
	self isCompilingMethod ifFalse: [ ^ self ].
	(missingHelperSelectors isNil or: [ missingHelperSelectors isEmpty ]) ifTrue: [ ^ self ].
	(self isFaultyCompilationPermitted or: [ (definingClass includesSelector: ast selector) not ])
		ifFalse: [ ^ self ].
	(self class isInstalled or: [
		 self class isSubscribed or: [
			 (definingClass class lookupSelector: #compiler) ~~ (Behavior >> #compiler) ] ])
		ifFalse: [ ^ self ].
	pending := Set withAll: aSelectorCollection.
	pending addAll: missingHelperSelectors.
	self class
		registerCaller: ast selector
		in: definingClass
		helpers: pending
]

{ #category : 'transforming' }
LLVMInlineSelfPlugin >> transform [

	| spec pragma selectors mode selectorModes wasAnalyzed initialVisited initialLocals methodExtraTemps |
	ast isMethod ifFalse: [ ^ self ].
	(#( #DoIt #DoItIn: ) includes: ast selector) ifTrue: [ ^ self ].

	definingClass := ast methodClass.
	(definingClass notNil and: [
		 self class isBypassedCaller: ast selector in: definingClass ]) ifTrue: [ ^ self ].

	hasError := false.
	activeErrorNode := nil.
	missingHelperSelectors := OrderedCollection new.
	spec := self parsePragmaSpecFrom: ast errorNode: nil.
	hasError ifTrue: [ ^ self ].
	spec ifNil: [
		"Method no longer carries <llvmInlineSelf:>: prune any stale dependency registration during real compilation"
		(definingClass notNil and: [ self isCompilingMethod ]) ifTrue: [
			self class unregisterCaller: ast selector in: definingClass ].
		^ self ].

	pragma := spec at: #pragma.
	selectors := spec at: #selectors.
	mode := spec at: #mode.

	"Reject classless methods and trait methods"
	definingClass ifNil: [
		self signalError: '<llvmInlineSelf:> cannot be used on a classless method' on: pragma.
		^ self ].
	definingClass isTrait ifTrue: [
		self signalError: '<llvmInlineSelf:> is not supported on trait methods' on: pragma.
		^ self ].

	"Validate every listed selector upfront (existence, self-cycle, #unchecked subclass override, helper invariants)"
	selectorModes := Dictionary new.
	initialVisited := Set with: ast selector.
	selectors do: [ :sel |
		| helperMethod |
		sel == ast selector ifTrue: [
			self signalError: 'Cyclic <llvmInlineSelf:> involving #' , sel on: pragma.
			^ self ].
		(self validateSelectorExistenceAndOverrides: sel mode: mode errorNode: pragma)
			ifFalse: [
				self registerPendingDependenciesFor: selectors.
				^ self ].
		helperMethod := definingClass lookupSelector: sel.
		(self
			 parseAndValidateHelper: helperMethod
			 selector: sel
			 mode: mode
			 visited: initialVisited
			 enclosingLocals: Set new
			 errorNode: pragma) ifNil: [ ^ self ].
		selectorModes at: sel put: mode ].

	wasAnalyzed := self hasAnalyzedSelfVariableIn: ast.
	self copyAST.
	self collectUsedNamesIn: ast.

	siteCounter := 0.
	inlinedCount := 0.
	recordedHelpers := Set withAll: selectors.
	methodExtraTemps := OrderedCollection new.

	initialLocals := Set new.
	ast argumentNames do: [ :n | initialLocals add: n asSymbol ].

	self
		rewriteSequence: ast body
		selectorModes: selectorModes
		depth: 0
		visited: initialVisited
		alreadyCheckedExactClass: false
		enclosingLocals: initialLocals
		sequenceValueUsed: false
		hoistTarget: methodExtraTemps.
	hasError ifTrue: [
		self registerPendingDependenciesFor: selectors.
		^ self ].

	self appendHoistedTemps: methodExtraTemps toSequence: ast body.

	self isCompilingMethod ifTrue: [
		self class
			registerCaller: ast selector
			in: definingClass
			helpers: recordedHelpers ].

	(inlinedCount > 0 and: [ wasAnalyzed ]) ifTrue: [
		self reanalyzeWithOuterScope: ast scope outerScope ]
]

{ #category : 'private' }
LLVMInlineSelfPlugin >> twoBranchSelectorFor: aOneBranchSelector [

	aOneBranchSelector == #ifTrue: ifTrue: [ ^ #ifTrue:ifFalse: ].
	aOneBranchSelector == #ifFalse: ifTrue: [ ^ #ifFalse:ifTrue: ].
	aOneBranchSelector == #ifNil: ifTrue: [ ^ #ifNil:ifNotNil: ].
	aOneBranchSelector == #ifNotNil: ifTrue: [ ^ #ifNotNil:ifNil: ].
	self error: 'Unexpected conditional selector: ' , aOneBranchSelector printString
]

{ #category : 'analysis' }
LLVMInlineSelfPlugin >> validateBindingsIn: helperAst helperClass: helperClass helperSelector: sel enclosingLocals: enclosingLocals errorNode: errorNode [
	"Verify that every non-local variable referenced by helperAst binds identically in definingClass and helperClass, and is not shadowed by an enclosing local in the caller"

	| boundNames |
	boundNames := Bag new.
	helperAst argumentNames do: [ :n | boundNames add: n asSymbol ].
	^ self
		  validateBindingsInNode: helperAst body
		  boundNames: boundNames
		  helperClass: helperClass
		  helperSelector: sel
		  enclosingLocals: enclosingLocals
		  errorNode: errorNode
]

{ #category : 'analysis' }
LLVMInlineSelfPlugin >> validateBindingsInNode: aNode boundNames: boundNames helperClass: helperClass helperSelector: sel enclosingLocals: enclosingLocals errorNode: errorNode [

	aNode isVariable ifTrue: [
		| varName |
		varName := aNode name asSymbol.
		((boundNames includes: varName) or: [
			 #( #self #super #thisContext ) includes: varName ]) ifTrue: [ ^ true ].
		^ self
			  validateNonLocalBinding: varName
			  helperClass: helperClass
			  helperSelector: sel
			  enclosingLocals: enclosingLocals
			  errorNode: errorNode ].

	aNode isBlock ifTrue: [
		| locals ok |
		locals := (aNode argumentNames , aNode body temporaryNames) collect: #asSymbol.
		locals do: [ :n | boundNames add: n ].
		ok := aNode body statements allSatisfy: [ :stmt |
			      self
				      validateBindingsInNode: stmt
				      boundNames: boundNames
				      helperClass: helperClass
				      helperSelector: sel
				      enclosingLocals: enclosingLocals
				      errorNode: errorNode ].
		locals do: [ :n | boundNames remove: n ].
		^ ok ].

	aNode isSequence ifTrue: [
		| locals ok |
		locals := aNode temporaryNames collect: #asSymbol.
		locals do: [ :n | boundNames add: n ].
		ok := aNode statements allSatisfy: [ :stmt |
			      self
				      validateBindingsInNode: stmt
				      boundNames: boundNames
				      helperClass: helperClass
				      helperSelector: sel
				      enclosingLocals: enclosingLocals
				      errorNode: errorNode ].
		locals do: [ :n | boundNames remove: n ].
		^ ok ].

	^ aNode children allSatisfy: [ :child |
		  self
			  validateBindingsInNode: child
			  boundNames: boundNames
			  helperClass: helperClass
			  helperSelector: sel
			  enclosingLocals: enclosingLocals
			  errorNode: errorNode ]
]

{ #category : 'analysis' }
LLVMInlineSelfPlugin >> validateNoCycleInNodes: aNodeCollection visited: visitedSelectors errorNode: errorNode [
	"Reject any `self` send targeting a selector already in visitedSelectors"

	aNodeCollection do: [ :root |
		root nodesDo: [ :node |
			(node isMessage and: [
				 (self isSelfVariableNode: node receiver) and: [
					 visitedSelectors includes: node selector ] ]) ifTrue: [
				self
					signalError: 'Cyclic <llvmInlineSelf:> involving #' , node selector
					on: errorNode.
				^ false ] ] ].
	^ true
]

{ #category : 'analysis' }
LLVMInlineSelfPlugin >> validateNonLocalBinding: varName helperClass: helperClass helperSelector: sel enclosingLocals: enclosingLocals errorNode: errorNode [

	| helperHasIvar callerHasIvar helperBinding callerBinding |
	(enclosingLocals includes: varName) ifTrue: [
		self
			signalError: 'Cannot inline #' , sel , ': variable ' , varName , ' is shadowed by a local variable in caller'
			on: errorNode.
		^ false ].

	helperHasIvar := helperClass allInstVarNames includes: varName.
	callerHasIvar := definingClass allInstVarNames includes: varName.

	helperHasIvar ifTrue: [
		(callerHasIvar and: [
			 (helperClass instVarIndexFor: varName ifAbsent: [ -1 ])
			 = (definingClass instVarIndexFor: varName ifAbsent: [ -2 ]) ])
			ifFalse: [
				self
					signalError: 'Cannot inline #' , sel , ': instance variable ' , varName , ' binds differently in '
						, (definingClass name ifNil: [ 'caller class' ]) , ' vs ' , (helperClass name ifNil: [ 'helper class' ])
					on: errorNode.
				^ false ].
		^ true ].

	callerHasIvar ifTrue: [
		self
			signalError: 'Cannot inline #' , sel , ': variable ' , varName , ' is shadowed by an instance variable in '
				, (definingClass name ifNil: [ 'caller class' ])
			on: errorNode.
		^ false ].

	helperBinding := helperClass bindingOf: varName.
	callerBinding := definingClass bindingOf: varName.
	(helperBinding notNil and: [ helperBinding == callerBinding ]) ifFalse: [
		self
			signalError: 'Cannot inline #' , sel , ': variable ' , varName , ' binds differently in '
				, (definingClass name ifNil: [ 'caller class' ]) , ' vs ' , (helperClass name ifNil: [ 'helper class' ])
			on: errorNode.
		^ false ].
	^ true
]

{ #category : 'analysis' }
LLVMInlineSelfPlugin >> validateReturnsIn: aNode helperSelector: sel inLoop: inLoop inNonInlinedBlock: inNonInlinedBlock errorNode: errorNode [
	"Reject `^` inside non-inlined blocks (non-local returns) and `^` inside inlined loops"

	aNode isReturn ifTrue: [
		inNonInlinedBlock ifTrue: [
			self
				signalError: 'Cannot inline #' , sel , ': helper contains a non-local return inside a block'
				on: errorNode.
			^ false ].
		inLoop ifTrue: [
			self
				signalError: 'Cannot inline #' , sel , ': helper contains a return inside a loop'
				on: errorNode.
			^ false ].
		^ self
			  validateReturnsIn: aNode value
			  helperSelector: sel
			  inLoop: inLoop
			  inNonInlinedBlock: inNonInlinedBlock
			  errorNode: errorNode ].

	aNode isBlock ifTrue: [
		"A BlockNode reached directly (not via an inlined conditional or inlined loop message) is non-inlined"
		^ self
			  validateReturnsIn: aNode body
			  helperSelector: sel
			  inLoop: inLoop
			  inNonInlinedBlock: true
			  errorNode: errorNode ].

	aNode isMessage ifTrue: [
		(self isInlinedLoopMessage: aNode) ifTrue: [
			| recvOk |
			recvOk := (self isInlinedLoopReceiverIn: aNode)
				          ifTrue: [
					          self
						          validateReturnsIn: aNode receiver body
						          helperSelector: sel
						          inLoop: true
						          inNonInlinedBlock: inNonInlinedBlock
						          errorNode: errorNode ]
				          ifFalse: [
					          self
						          validateReturnsIn: aNode receiver
						          helperSelector: sel
						          inLoop: inLoop
						          inNonInlinedBlock: inNonInlinedBlock
						          errorNode: errorNode ].
			recvOk ifFalse: [ ^ false ].
			aNode arguments withIndexDo: [ :arg :idx |
				| ok |
				ok := (self isInlinedLoopBlockArg: arg at: idx in: aNode)
					      ifTrue: [
						      self
							      validateReturnsIn: arg body
							      helperSelector: sel
							      inLoop: true
							      inNonInlinedBlock: inNonInlinedBlock
							      errorNode: errorNode ]
					      ifFalse: [
						      self
							      validateReturnsIn: arg
							      helperSelector: sel
							      inLoop: inLoop
							      inNonInlinedBlock: inNonInlinedBlock
							      errorNode: errorNode ].
				ok ifFalse: [ ^ false ] ].
			^ true ].

		(self
			 validateReturnsIn: aNode receiver
			 helperSelector: sel
			 inLoop: inLoop
			 inNonInlinedBlock: inNonInlinedBlock
			 errorNode: errorNode) ifFalse: [ ^ false ].
		aNode arguments withIndexDo: [ :arg :idx |
			| ok |
			ok := (self isInlinedConditionalBlockArg: arg at: idx in: aNode)
				      ifTrue: [
					      self
						      validateReturnsIn: arg body
						      helperSelector: sel
						      inLoop: inLoop
						      inNonInlinedBlock: inNonInlinedBlock
						      errorNode: errorNode ]
				      ifFalse: [
					      self
						      validateReturnsIn: arg
						      helperSelector: sel
						      inLoop: inLoop
						      inNonInlinedBlock: inNonInlinedBlock
						      errorNode: errorNode ].
			ok ifFalse: [ ^ false ] ].
		^ true ].

	^ aNode children allSatisfy: [ :child |
		  self
			  validateReturnsIn: child
			  helperSelector: sel
			  inLoop: inLoop
			  inNonInlinedBlock: inNonInlinedBlock
			  errorNode: errorNode ]
]

{ #category : 'analysis' }
LLVMInlineSelfPlugin >> validateSelectorExistenceAndOverrides: sel mode: mode errorNode: errorNode [

	| helperMethod |
	helperMethod := definingClass lookupSelector: sel.
	helperMethod ifNil: [
		missingHelperSelectors ifNotNil: [ missingHelperSelectors add: sel ].
		self
			signalError: 'Unknown <llvmInlineSelf:> selector #' , sel , ' in ' , (definingClass name ifNil: [ 'anonymous class' ])
			on: errorNode.
		^ false ].
	mode == #unchecked ifTrue: [
		definingClass allSubclasses
			detect: [ :sub | sub includesSelector: sel ]
			ifFound: [ :sub |
				self
					signalError: '<llvmInlineSelf:mode: #unchecked> cannot inline #' , sel , ' because subclass '
						, (sub name ifNil: [ 'an anonymous subclass' ]) , ' overrides it'
					on: errorNode.
				^ false ] ].
	^ true
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> collectTraitUsersOf: aBehavior changing: aSelectorCollection into: aBehaviorSet selectors: aSelectorSet [
	"Add to aBehaviorSet the classes and traits that use the trait aBehavior, directly or through another trait, and to aSelectorSet the names under which they see aSelectorCollection (aliases)"

	(aBehavior isTrait and: [ aBehavior respondsTo: #traitUsers ]) ifFalse: [ ^ self ].
	aBehavior traitUsers do: [ :user |
		| userSelectors |
		userSelectors := aSelectorCollection asSet.
		aSelectorCollection do: [ :each |
			userSelectors addAll: (user traitComposition reverseAlias: each) ].
		aBehaviorSet add: user.
		aSelectorSet addAll: userSelectors.
		self collectTraitUsersOf: user changing: userSelectors into: aBehaviorSet selectors: aSelectorSet ]
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> isBehavior: aBehavior relatedToAnyOf: aBehaviorCollection [
	"Answer whether aBehavior is one of aBehaviorCollection, or a superclass or subclass of one"

	^ aBehaviorCollection anySatisfy: [ :each |
		  aBehavior == each or: [
			  (aBehavior inheritsFrom: each) or: [ each inheritsFrom: aBehavior ] ] ]
]

{ #category : 'dependency tracking' }
LLVMInlineSelfPlugin class >> updateUsersOfTrait: aTrait selector: aSelector isRemoval: isRemoval [
	"Pharo announces the change of a trait method before it copies the change to the users of the trait, so a caller that I recompile now would find the old helper there. Do that step first; that Pharo repeats it later changes nothing."

	isRemoval
		ifTrue: [
			aTrait localMethodDict removeKey: aSelector ifAbsent: [  ].
			TraitChange removeSelector: aSelector on: aTrait ]
		ifFalse: [ TraitChange addSelector: aSelector on: aTrait ]
]
