"
I am the abstract base class for `<llvm*>` OpalCompiler AST plugins (`OCStaticASTCompilerPlugin`) in `llvm.st`.

I provide:
- Pharo 12–15 compatible compilation context and AST node constructors (`OC*Node` on Pharo 14+, `RB*Node` on Pharo 12–13);
- Opal-native compile-error reporting via `OCErrorNotice` (Pharo 14+) / `RBErrorNotice` (Pharo 12–13), honoring browser requestors, `failBlock:`, and `permitFaulty:`;
- global/local class-reference AST construction (emitting a global binding reference for named classes in their environment so `allReferencesTo:` and AOT bytecode keys survive class shape changes, falling back to a literal only for anonymous or lexically shadowed behaviors);
- automatic recompilation of installed local methods (with source code) on classes and traits registered in `Smalltalk globals` carrying any of `self class pragmaSelectors` on `install` and `uninstall`.
"
Class {
	#name : 'LLVMPragmaPlugin',
	#superclass : 'OCStaticASTCompilerPlugin',
	#category : 'LLVM-Compiler',
	#package : 'LLVM-Compiler'
}

{ #category : 'accessing' }
LLVMPragmaPlugin class >> compilationContextClass [
	"OCCompilationContext in Pharo 14+, CompilationContext in Pharo 12-13"

	^ Smalltalk globals
		  at: #OCCompilationContext
		  ifAbsent: [ Smalltalk globals at: #CompilationContext ]
]

{ #category : 'compiling' }
LLVMPragmaPlugin class >> compile: aSourceString in: aBehavior [
	"Compile aSourceString in aBehavior with this plugin enabled and answer the CompiledMethod"

	^ aBehavior compiler
		  addParsePlugin: self;
		  source: aSourceString;
		  compile
]

{ #category : 'accessing' }
LLVMPragmaPlugin class >> compileErrorClass [
	"Exception class (or ExceptionSet on Pharo 15+ where Behavior>>#compile: signals OCCompilationError while OpalCompiler>>#compile signals OCCodeError; OCCodeError on Pharo 14; CodeError on Pharo 12-13)"

	| primary secondary |
	primary := Smalltalk globals
		           at: #OCCodeError
		           ifAbsent: [ Smalltalk globals at: #CodeError ].
	secondary := Smalltalk globals at: #OCCompilationError ifAbsent: [ nil ].
	^ secondary
		  ifNil: [ primary ]
		  ifNotNil: [ primary , secondary ]
]

{ #category : 'installing' }
LLVMPragmaPlugin class >> install [
	"Register myself as a default OpalCompiler parse plugin and recompile installed methods carrying my pragmas"

	| plugins |
	self == LLVMPragmaPlugin ifTrue: [
		self error: 'Install a concrete LLVMPragmaPlugin subclass (or LLVMCompiler) instead' ].
	plugins := self compilationContextClass defaultParseTransformationPlugins.
	(plugins includes: self) ifTrue: [ ^ self ].
	self compilationContextClass addDefaultParseTransformationPlugin: self.
	self recompileAnnotatedMethods
]

{ #category : 'testing' }
LLVMPragmaPlugin class >> isInstalled [

	^ self compilationContextClass defaultParseTransformationPlugins includes: self
]

{ #category : 'accessing' }
LLVMPragmaPlugin class >> pragmaSelectors [
	"Answer the pragma selectors handled by this plugin (used to recompile affected methods on install/uninstall)"

	^ #(  )
]

{ #category : 'installing' }
LLVMPragmaPlugin class >> recompileAnnotatedMethods [
	"Recompile all installed local methods with source code on classes and traits registered in Smalltalk globals bearing any of my pragma selectors. Anonymous classes and classes outside Smalltalk globals are not touched."

	| selectors |
	selectors := self pragmaSelectors.
	selectors isEmpty ifTrue: [ ^ self ].
	Smalltalk globals allClassesAndTraits do: [ :classOrTrait |
		{ classOrTrait. classOrTrait classSide } do: [ :behavior |
			| toRecompile |
			toRecompile := OrderedCollection new.
			behavior localMethods do: [ :method |
				((method pragmas anySatisfy: [ :p | selectors includes: p selector ])
					and: [ method hasSourceCode ])
					ifTrue: [ toRecompile add: method selector ] ].
			toRecompile do: [ :sel |
				[ behavior recompile: sel ]
					on: self compileErrorClass
					do: [ :err | "Skip malformed pragmas so one invalid method never aborts recompiling the rest" ] ] ] ]
]

{ #category : 'installing' }
LLVMPragmaPlugin class >> uninstall [
	"Remove myself from the default OpalCompiler parse plugins and recompile installed methods carrying my pragmas"

	| plugins |
	plugins := self compilationContextClass defaultParseTransformationPlugins.
	(plugins includes: self) ifFalse: [ ^ self ].
	plugins remove: self ifAbsent: [  ].
	self recompileAnnotatedMethods
]

{ #category : 'class initialization' }
LLVMPragmaPlugin class >> unload [

	self uninstall
]

{ #category : 'ast nodes' }
LLVMPragmaPlugin >> assign: aVarName value: aValueNode [

	^ self assignmentNodeClass
		  variable: (self varNode: aVarName)
		  value: aValueNode
]

{ #category : 'ast nodes' }
LLVMPragmaPlugin >> assignmentNodeClass [

	^ Smalltalk globals
		  at: #OCAssignmentNode
		  ifAbsent: [ Smalltalk globals at: #RBAssignmentNode ]
]

{ #category : 'ast nodes' }
LLVMPragmaPlugin >> behaviorReferenceNodeFor: aBehavior shadowedNames: aLocalShadowSet [
	"Answer an AST node evaluating to aBehavior.
	For named non-anonymous classes whose name is registered in their environment (even while ShiftClassInstaller is migrating the class shape before re-binding the global) and not lexically shadowed by a local/ivar/classVar/poolVar, emit a global VariableNode (or `Global class` on the class side). Fall back to a direct literal only for anonymous, unregistered, or lexically shadowed behaviors."

	| instSide globalName env |
	instSide := aBehavior instanceSide.
	instSide isAnonymous ifTrue: [ ^ self literalNode: aBehavior ].
	globalName := instSide name.
	globalName ifNil: [ ^ self literalNode: aBehavior ].
	env := instSide environment ifNil: [ Smalltalk globals ].
	(env includesKey: globalName) ifFalse: [ ^ self literalNode: aBehavior ].
	(aLocalShadowSet includes: globalName) ifTrue: [ ^ self literalNode: aBehavior ].
	^ aBehavior isClassSide
		  ifTrue: [ self message: (self varNode: globalName) selector: #class arguments: #(  ) ]
		  ifFalse: [ self varNode: globalName ]
]

{ #category : 'ast nodes' }
LLVMPragmaPlugin >> blockNode: aSequenceNode [

	^ self blockNodeClass body: aSequenceNode
]

{ #category : 'ast nodes' }
LLVMPragmaPlugin >> blockNodeClass [

	^ Smalltalk globals
		  at: #OCBlockNode
		  ifAbsent: [ Smalltalk globals at: #RBBlockNode ]
]

{ #category : 'analysis' }
LLVMPragmaPlugin >> collectBehaviorVariableNamesFor: aBehavior into: aSymbolSet [
	"Add all inst vars, class vars, and shared pool vars lexically visible inside methods of aBehavior"

	| instSide |
	aBehavior ifNil: [ ^ self ].
	aBehavior allInstVarNames do: [ :n | aSymbolSet add: n asSymbol ].
	instSide := aBehavior instanceSide.
	instSide allClassVarNames do: [ :n | aSymbolSet add: n asSymbol ].
	instSide allSharedPools do: [ :pool |
		pool classVarNames do: [ :n | aSymbolSet add: n asSymbol ] ]
]

{ #category : 'analysis' }
LLVMPragmaPlugin >> collectLocalDeclaredNamesIn: aMethodNode forBehavior: aBehavior into: aSymbolSet [
	"Add all lexically declared names visible in aMethodNode (ivars, classVars, sharedPool vars, method args, temps, block args) without adding free global variable reads"

	self collectBehaviorVariableNamesFor: aBehavior into: aSymbolSet.
	aMethodNode argumentNames do: [ :n | aSymbolSet add: n asSymbol ].
	aMethodNode nodesDo: [ :node |
		node isSequence ifTrue: [ node temporaryNames do: [ :n | aSymbolSet add: n asSymbol ] ].
		node isBlock ifTrue: [ node argumentNames do: [ :n | aSymbolSet add: n asSymbol ] ] ]
]

{ #category : 'analysis' }
LLVMPragmaPlugin >> containsThisContextIn: aNode [

	aNode nodesDo: [ :node |
		(node isVariable and: [ node name = #thisContext ]) ifTrue: [ ^ true ] ].
	^ false
]

{ #category : 'ast nodes' }
LLVMPragmaPlugin >> errorNoticeClass [

	^ Smalltalk globals
		  at: #OCErrorNotice
		  ifAbsent: [ Smalltalk globals at: #RBErrorNotice ]
]

{ #category : 'ast nodes' }
LLVMPragmaPlugin >> freshName: aPrefix notIn: usedNames [
	"Answer aPrefix, or aPrefix with the first free number, and add it to the symbols of usedNames"

	| candidate index |
	candidate := aPrefix asSymbol.
	index := 1.
	[ usedNames includes: candidate ] whileTrue: [
		index := index + 1.
		candidate := (aPrefix , '_' , index printString) asSymbol ].
	usedNames add: candidate.
	^ candidate asString
]

{ #category : 'analysis' }
LLVMPragmaPlugin >> hasAnalyzedSelfVariableIn: aNode [
	"Before semantic analysis (addParsePlugin:), `self` is still an unresolved variable (isSelfVariable = false);
	after semantic analysis (addPlugin:), semantic analysis has bound `self` (isSelfVariable = true)."

	aNode nodesDo: [ :node |
		(node isVariable and: [ node name = #self and: [ node isSelfVariable ] ])
			ifTrue: [ ^ true ] ].
	^ false
]

{ #category : 'ast nodes' }
LLVMPragmaPlugin >> literalNode: aValue [

	^ self literalValueNodeClass value: aValue
]

{ #category : 'ast nodes' }
LLVMPragmaPlugin >> literalValueNodeClass [

	^ Smalltalk globals
		  at: #OCLiteralValueNode
		  ifAbsent: [ Smalltalk globals at: #RBLiteralValueNode ]
]

{ #category : 'ast nodes' }
LLVMPragmaPlugin >> message: aReceiver selector: aSelector arguments: anArray [

	^ self messageNodeClass
		  receiver: aReceiver
		  selector: (self selectorNodeClass value: aSelector)
		  arguments: anArray asOrderedCollection
]

{ #category : 'ast nodes' }
LLVMPragmaPlugin >> messageNodeClass [

	^ Smalltalk globals
		  at: #OCMessageNode
		  ifAbsent: [ Smalltalk globals at: #RBMessageNode ]
]

{ #category : 'analysis' }
LLVMPragmaPlugin >> pragmasNamedAnyOf: aSelectorCollection in: aMethodNode [

	^ aMethodNode pragmas select: [ :pragma |
		  aSelectorCollection includes: pragma selector ]
]

{ #category : 'ast nodes' }
LLVMPragmaPlugin >> returnNode: aValueNode [

	^ self returnNodeClass value: aValueNode
]

{ #category : 'ast nodes' }
LLVMPragmaPlugin >> returnNodeClass [

	^ Smalltalk globals
		  at: #OCReturnNode
		  ifAbsent: [ Smalltalk globals at: #RBReturnNode ]
]

{ #category : 'ast nodes' }
LLVMPragmaPlugin >> selectorNodeClass [

	^ Smalltalk globals
		  at: #OCSelectorNode
		  ifAbsent: [ Smalltalk globals at: #RBSelectorNode ]
]

{ #category : 'ast nodes' }
LLVMPragmaPlugin >> selfNode [

	^ self variableNodeClass selfNode
]

{ #category : 'ast nodes' }
LLVMPragmaPlugin >> sequenceNode: aStatementCollection [

	^ self
		  sequenceNodeTemporaries: #(  )
		  statements: aStatementCollection
]

{ #category : 'ast nodes' }
LLVMPragmaPlugin >> sequenceNodeClass [

	^ Smalltalk globals
		  at: #OCSequenceNode
		  ifAbsent: [ Smalltalk globals at: #RBSequenceNode ]
]

{ #category : 'ast nodes' }
LLVMPragmaPlugin >> sequenceNodeTemporaries: aTempCollection statements: aStatementCollection [

	^ self sequenceNodeClass
		  temporaries: aTempCollection asOrderedCollection
		  statements: aStatementCollection asOrderedCollection
]

{ #category : 'testing' }
LLVMPragmaPlugin >> isFaultyCompilationPermitted [
	"Answer true if the active OpalCompiler or CompilationContext permits faulty compilation (e.g. permitFaulty: true during Monticello/Tonel loading or +optionParseErrors).
	In Pharo 12-15, permitFaulty lives on OpalCompiler rather than on CompilationContext/OCCompilationContext, so locate the active compiler frame matching ast compilationContext when present."

	| ctx frame |
	ctx := ast compilationContext.
	ctx ifNotNil: [
		((ctx respondsTo: #permitFaulty) and: [ ctx permitFaulty == true ]) ifTrue: [ ^ true ].
		((ctx respondsTo: #optionParseErrors) and: [ ctx optionParseErrors == true ]) ifTrue: [ ^ true ] ].
	frame := thisContext sender.
	[ frame notNil ] whileTrue: [
		| recv |
		recv := frame receiver.
		((recv isKindOf: OpalCompiler) and: [
			 ctx isNil or: [ recv compilationContext == ctx ] ]) ifTrue: [
			^ (recv respondsTo: #permitFaulty) and: [ recv permitFaulty == true ] ].
		frame := frame sender ].
	^ false
]

{ #category : 'error handling' }
LLVMPragmaPlugin >> signalCompileError: aMessageString on: aProgramNode [
	"Attach an Opal error notice to aProgramNode so OpalCompiler handles browser requestors, failBlock:, permitFaulty:, and OCCodeError/CodeError reporting natively.
	If invoked post-parse (via addPlugin: instead of addParsePlugin:) after Opal's notice check has already run, signal directly unless permitFaulty is enabled."

	| notice ctx isPostParse |
	notice := self errorNoticeClass new
		          node: aProgramNode;
		          messageText: aMessageString;
		          yourself.
	aProgramNode addNotice: notice.
	ctx := ast compilationContext.
	isPostParse := ctx notNil and: [
		               (ctx astParseTransformPlugins includes: self class) not ].
	(isPostParse and: [ self isFaultyCompilationPermitted not ]) ifTrue: [
		notice signalError ]
]

{ #category : 'ast nodes' }
LLVMPragmaPlugin >> varNode: aName [

	^ self variableNodeClass named: aName
]

{ #category : 'ast nodes' }
LLVMPragmaPlugin >> variableNodeClass [

	^ Smalltalk globals
		  at: #OCVariableNode
		  ifAbsent: [ Smalltalk globals at: #RBVariableNode ]
]

{ #category : 'private' }
LLVMPragmaPlugin >> reanalyzeWithOuterScope: aScope [
	"Bind the variables of the transformed AST again. Since Pharo 15 2026-12-22 the analyzer also needs the package whose extensions the method sees."

	| analyzer cls |
	analyzer := ast compilationContext semanticAnalyzerClass new
		            compilationContext: ast compilationContext;
		            outerScope: aScope;
		            yourself.
	(analyzer respondsTo: #package:) ifTrue: [
		cls := ast methodClass ifNil: [ UndefinedObject ].
		analyzer package: cls package ].
	analyzer analyze: ast
]

{ #category : 'transforming' }
LLVMPragmaPlugin >> renameVariablesIn: aNode using: renameDict [

	(aNode isNil or: [ renameDict isEmpty ]) ifTrue: [ ^ aNode ].
	aNode isVariable ifTrue: [
		renameDict at: aNode name asSymbol ifPresent: [ :newName |
			aNode name: newName ].
		^ aNode ].
	aNode isBlock ifTrue: [
		| inner |
		inner := renameDict copy.
		aNode arguments do: [ :arg | inner removeKey: arg name asSymbol ifAbsent: [  ] ].
		aNode body temporaries do: [ :tmp | inner removeKey: tmp name asSymbol ifAbsent: [  ] ].
		inner isEmpty ifFalse: [
			aNode body statements do: [ :s | self renameVariablesIn: s using: inner ] ].
		^ aNode ].
	aNode isSequence ifTrue: [
		| inner |
		inner := renameDict copy.
		aNode temporaries do: [ :tmp | inner removeKey: tmp name asSymbol ifAbsent: [  ] ].
		inner isEmpty ifFalse: [
			aNode statements do: [ :s | self renameVariablesIn: s using: inner ] ].
		^ aNode ].
	aNode isCascade ifTrue: [
		self renameVariablesIn: aNode receiver using: renameDict.
		aNode messages do: [ :m |
			m arguments do: [ :arg | self renameVariablesIn: arg using: renameDict ] ].
		^ aNode ].
	aNode children do: [ :child | self renameVariablesIn: child using: renameDict ].
	^ aNode
]

{ #category : 'analysis' }
LLVMPragmaPlugin >> collectCapturedNamesIn: aNode boundNames: boundNames inClosure: inClosure inlinedBlocks: inlinedBlocks into: aSymbolSet [
	"Collect the variable names that a real closure inside aNode uses and that are not declared inside aNode"

	| locals isClosure |
	aNode isVariable ifTrue: [
		(inClosure and: [ (boundNames includes: aNode name asSymbol) not ])
			ifTrue: [ aSymbolSet add: aNode name asSymbol ].
		^ self ].
	locals := boundNames.
	aNode isBlock ifTrue: [
		locals := locals copyWithAll: (aNode argumentNames collect: #asSymbol) ].
	aNode isSequence ifTrue: [
		locals := locals copyWithAll: (aNode temporaryNames collect: #asSymbol) ].
	isClosure := inClosure or: [ aNode isBlock and: [ (inlinedBlocks includes: aNode) not ] ].
	aNode isMessage ifTrue: [ inlinedBlocks addAll: (self blocksInlinedBy: aNode) ].
	(aNode isSequence ifTrue: [ aNode statements ] ifFalse: [ aNode children ]) do: [ :child |
		self
			collectCapturedNamesIn: child
			boundNames: locals
			inClosure: isClosure
			inlinedBlocks: inlinedBlocks
			into: aSymbolSet ]
]

{ #category : 'analysis' }
LLVMPragmaPlugin >> blocksInlinedBy: aMessageNode [
	"Answer the literal blocks that Opal compiles in place, without a closure, when it compiles aMessageNode"

	| blocks |
	aMessageNode isInlined ifFalse: [ ^ #(  ) ].
	blocks := ({ aMessageNode receiver } , aMessageNode arguments asArray) select: [ :each | each isBlock ].
	aMessageNode isInlineCase ifTrue: [
		aMessageNode arguments first statements do: [ :association |
			blocks := blocks , { association receiver. association arguments first } ] ].
	^ blocks
]

{ #category : 'analysis' }
LLVMPragmaPlugin >> isInlinedConditionalMessage: aNode [
	"Answer true iff aNode is a message whose block arguments Opal compiles in place and runs at most once each time (not a loop body)"

	^ aNode isMessage and: [
		  aNode isInlined and: [
			  aNode isInlineIf or: [ aNode isInlineIfNil or: [ aNode isInlineAndOr ] ] ] ]
]

{ #category : 'transforming' }
LLVMPragmaPlugin >> hoistConditionalTemporariesIn: aSequenceNode naming: aNameBlock [
	"aSequenceNode is a body that had an activation of its own in the source (a method, a helper or a callcc block) and that my transformation runs in the activation of another loop or method. Remove from it the temporaries that are nil only because that activation was new, give each one the name that aNameBlock answers for its old name, and answer the new names in order. The caller declares them and sets them to nil once for each run of the body.

	These are the temporaries of inlined conditional blocks that no closure captures: for Opal they are plain slots of the activation, which keep their value when a loop in the body enters the block again. Opal itself sets the temporaries of an inlined loop body to nil in each iteration, and makes a new vector for captured temporaries each time it enters a block, so those stay where they are."

	| hoistedNames |
	hoistedNames := OrderedCollection new.
	self
		hoistConditionalTemporariesIn: aSequenceNode
		inlinedBlocks: IdentitySet new
		naming: aNameBlock
		into: hoistedNames.
	^ hoistedNames
]

{ #category : 'transforming' }
LLVMPragmaPlugin >> hoistConditionalTemporariesIn: aNode inlinedBlocks: inlinedBlocks naming: aNameBlock into: hoistedNames [
	(aNode isBlock and: [ (inlinedBlocks includes: aNode) not ]) ifTrue: [ "a closure has its own activation" ^ self ].
	aNode isMessage ifTrue: [
		inlinedBlocks addAll: (self blocksInlinedBy: aNode).
		(self isInlinedConditionalMessage: aNode) ifTrue: [
			aNode arguments do: [ :block |
				self hoistTemporariesOfBlock: block naming: aNameBlock into: hoistedNames ] ] ].
	aNode children do: [ :child |
		self
			hoistConditionalTemporariesIn: child
			inlinedBlocks: inlinedBlocks
			naming: aNameBlock
			into: hoistedNames ]
]

{ #category : 'transforming' }
LLVMPragmaPlugin >> hoistTemporariesOfBlock: aBlockNode naming: aNameBlock into: hoistedNames [
	| body captured renames |
	body := aBlockNode body.
	body temporaries isEmpty ifTrue: [ ^ self ].
	captured := self namesCapturedIn: body.
	renames := Dictionary new.
	body temporaryNames do: [ :name |
		(captured includes: name asSymbol) ifFalse: [
			renames at: name asSymbol put: (hoistedNames add: (aNameBlock value: name) asString) ] ].
	body temporaries: (body temporaries select: [ :each | captured includes: each name asSymbol ]).
	body statements do: [ :statement | self renameVariablesIn: statement using: renames ]
]

{ #category : 'analysis' }
LLVMPragmaPlugin >> namesCapturedIn: aSequenceNode [
	"Answer the names, among those visible to the statements of aSequenceNode, that a real closure in these statements uses"

	| captured |
	captured := Set new.
	aSequenceNode statements do: [ :statement |
		self
			collectCapturedNamesIn: statement
			boundNames: #(  )
			inClosure: false
			inlinedBlocks: IdentitySet new
			into: captured ].
	^ captured
]

{ #category : 'ast nodes' }
LLVMPragmaPlugin >> dynamicArrayNode: aStatementCollection [

	^ self dynamicArrayNodeClass statements: aStatementCollection asOrderedCollection
]

{ #category : 'ast nodes' }
LLVMPragmaPlugin >> dynamicArrayNodeClass [

	^ Smalltalk globals
		  at: #OCArrayNode
		  ifAbsent: [ Smalltalk globals at: #RBArrayNode ]
]
