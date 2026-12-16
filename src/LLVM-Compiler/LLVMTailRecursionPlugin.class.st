"
I am an opt-in OpalCompiler AST plugin (`OCStaticASTCompilerPlugin`) that rewrites self-tail-recursive methods into `whileTrue` loops with zero VM changes.

A method opts in with a pragma:

```smalltalk
gcd: a with: b
	<llvmTailRecursive>
	b = 0 ifTrue: [ ^ a ].
	^ self gcd: b with: a \\ b
```

- `<llvmTailRecursive>` (or `<llvmTailRecursive: #checked>`): safe polymorphic mode. On entry, a single guard checks `self class == DefiningClass or: [ (self class lookupSelector: #selector) == (DefiningClass lookupSelector: #selector) ]` (without touching `thisContext` or allocating any block). When true, self-tail-calls rebind arguments in parallel and jump back to the start of the method in O(1) stack space; when a subclass overrides the selector (including via `super`), execution falls back to a normal dynamic `self` send so open recursion is preserved.
- `<llvmTailRecursive: #unchecked>`: closed-recursion mode with no entry guard, for private/final helpers or maximum loop throughput.

## Activation

1. Per-class opt-in (zero global effect):
```smalltalk
MyClass class >> compiler
	^ super compiler addParsePlugin: LLVMTailRecursionPlugin
```
2. System-wide opt-in (a no-op on any method without an `<llvmTailRecursive>` pragma):
```smalltalk
LLVMTailRecursionPlugin install.
LLVMTailRecursionPlugin uninstall.
```
3. One-shot compilation:
```smalltalk
LLVMTailRecursionPlugin compile: source in: MyClass
```

## Semantics preserved

- Parallel argument evaluation (left-to-right into temporaries before rebinding).
- Original method temporaries are moved inside the loop so they reset to `nil` on every iteration and escaping closures capture a fresh temp-vector slot per iteration.
- Arguments captured by potentially escaping closures get a per-iteration local copy inside the loop so each closure captures its own iteration's value.
- Block parameter / temporary shadowing is respected when renaming arguments.
- Only true tail positions are transformed: top-level `^`, branches of single-shot inlined conditionals (`ifTrue:`, `ifFalse:`, `ifTrue:ifFalse:`, `ifFalse:ifTrue:`, `ifNil:`, `ifNotNil:`, `ifNil:ifNotNil:`, `ifNotNil:ifNil:`), and `^` over `and:` / `or:`. Non-inlined blocks (`ensure:`, `ifCurtailed:`, `on:do:`, `do:`, `to:do:`, etc.) and methods referencing `thisContext` are left untouched.
"
Class {
	#name : 'LLVMTailRecursionPlugin',
	#superclass : 'OCStaticASTCompilerPlugin',
	#instVars : [
		'usedNames',
		'argMap',
		'nextArgMap',
		'iterArgMap',
		'loopVarName',
		'canLoopVarName',
		'checkedMode',
		'definingClass',
		'transformedCount'
	],
	#category : 'LLVM-Compiler',
	#package : 'LLVM-Compiler'
}

{ #category : 'compiling' }
LLVMTailRecursionPlugin class >> compile: aSourceString in: aBehavior [
	"Compile aSourceString in aBehavior with this plugin enabled and answer the CompiledMethod"

	^ aBehavior compiler
		  addParsePlugin: self;
		  source: aSourceString;
		  compile
]

{ #category : 'accessing' }
LLVMTailRecursionPlugin class >> compilationContextClass [
	"OCCompilationContext in Pharo 14+, CompilationContext in Pharo 12-13"

	^ Smalltalk globals
		  at: #OCCompilationContext
		  ifAbsent: [ Smalltalk globals at: #CompilationContext ]
]

{ #category : 'accessing' }
LLVMTailRecursionPlugin class >> defaultPriority [

	^ 100
]

{ #category : 'installing' }
LLVMTailRecursionPlugin class >> install [
	"Register myself as a default OpalCompiler parse plugin so any method with <llvmTailRecursive> is transformed"

	<script>
	| plugins |
	plugins := self compilationContextClass defaultParseTransformationPlugins.
	(plugins includes: self) ifFalse: [
		self compilationContextClass addDefaultParseTransformationPlugin: self ]
]

{ #category : 'testing' }
LLVMTailRecursionPlugin class >> isInstalled [

	^ self compilationContextClass defaultParseTransformationPlugins includes: self
]

{ #category : 'installing' }
LLVMTailRecursionPlugin class >> uninstall [
	"Remove myself from the default OpalCompiler parse plugins"

	<script>
	self compilationContextClass defaultParseTransformationPlugins
		remove: self
		ifAbsent: [  ]
]

{ #category : 'class initialization' }
LLVMTailRecursionPlugin class >> unload [

	self uninstall
]

{ #category : 'ast nodes' }
LLVMTailRecursionPlugin >> assignmentNodeClass [

	^ Smalltalk globals
		  at: #OCAssignmentNode
		  ifAbsent: [ Smalltalk globals at: #RBAssignmentNode ]
]

{ #category : 'ast nodes' }
LLVMTailRecursionPlugin >> assign: aVarName value: aValueNode [

	^ self assignmentNodeClass
		  variable: (self varNode: aVarName)
		  value: aValueNode
]

{ #category : 'ast nodes' }
LLVMTailRecursionPlugin >> blockNode: aSequenceNode [

	^ self blockNodeClass body: aSequenceNode
]

{ #category : 'ast nodes' }
LLVMTailRecursionPlugin >> blockNodeClass [

	^ Smalltalk globals
		  at: #OCBlockNode
		  ifAbsent: [ Smalltalk globals at: #RBBlockNode ]
]

{ #category : 'ast building' }
LLVMTailRecursionPlugin >> buildCanLoopInitStatement [
	"__tr_canLoop := self class == DefiningClass or: [ (self class lookupSelector: #sel) == (DefiningClass lookupSelector: #sel) ]"

	| selfClassMsg exactClassCheck lookupMsg defMethodMsg fallbackCheck orMsg |
	selfClassMsg := self message: self selfNode selector: #class arguments: #(  ).
	exactClassCheck := self
		                   message: selfClassMsg
		                   selector: #==
		                   arguments: { self literalNode: definingClass }.
	lookupMsg := self
		             message: (self message: self selfNode selector: #class arguments: #(  ))
		             selector: #lookupSelector:
		             arguments: { self literalNode: ast selector }.
	defMethodMsg := self
		                message: (self literalNode: definingClass)
		                selector: #lookupSelector:
		                arguments: { self literalNode: ast selector }.
	fallbackCheck := self message: lookupMsg selector: #== arguments: { defMethodMsg }.
	orMsg := self
		         message: exactClassCheck
		         selector: #or:
		         arguments: { self blockNode: (self sequenceNode: { fallbackCheck }) }.
	^ self assign: canLoopVarName value: orMsg
]

{ #category : 'ast building' }
LLVMTailRecursionPlugin >> buildTailCallStatementsFor: aMessageNode shadowed: shadowedNames [
	"Build statements that evaluate aMessageNode's arguments into next-arg temps, guard polymorphism if checked, rebind outer loop temps, and set __tr_loop := true"

	| stmts argNames fallbackArgs |
	stmts := OrderedCollection new.
	argNames := ast argumentNames.
	aMessageNode arguments withIndexDo: [ :argExpr :idx |
		| rewrittenArg nextName |
		rewrittenArg := self rewriteNonTailExpression: argExpr shadowed: shadowedNames.
		nextName := nextArgMap at: (argNames at: idx).
		stmts add: (self assign: nextName value: rewrittenArg) ].
	checkedMode ifTrue: [
		fallbackArgs := argNames collect: [ :name | self varNode: (nextArgMap at: name) ].
		stmts add: (self
				 message: (self varNode: canLoopVarName)
				 selector: #ifFalse:
				 arguments: {
						 self blockNode: (self sequenceNode: {
								  self returnNode:
									  (self message: self selfNode selector: ast selector arguments: fallbackArgs) }) }) ].
	argNames do: [ :name |
		stmts add: (self assign: (argMap at: name) value: (self varNode: (nextArgMap at: name))) ].
	stmts add: (self assign: loopVarName value: (self literalNode: true)).
	transformedCount := transformedCount + 1.
	^ stmts
]

{ #category : 'analysis' }
LLVMTailRecursionPlugin >> collectCapturedArgumentNamesIn: aNode into: capturedSet inEscapingBlock: escaping shadowed: shadowedBag [
	"Find method arguments referenced inside any potentially escaping (non-inlined) block.
	Every BlockNode is treated as escaping unless its parent MessageNode inlines it without creating a closure."

	| inlinedArgs recvInlined |
	aNode isVariable ifTrue: [
		(escaping and: [
			 (ast argumentNames includes: aNode name) and: [ (shadowedBag includes: aNode name) not ] ])
			ifTrue: [ capturedSet add: aNode name ].
		^ self ].
	aNode isBlock ifTrue: [
		^ self
			  collectCapturedInBlock: aNode
			  into: capturedSet
			  inEscapingBlock: true
			  shadowed: shadowedBag ].
	aNode isMessage ifTrue: [
		recvInlined := aNode receiver isBlock and: [
			               #( #whileTrue #whileFalse #whileTrue: #whileFalse: ) includes:
				               aNode selector ].
		recvInlined
			ifTrue: [
				self
					collectCapturedInBlock: aNode receiver
					into: capturedSet
					inEscapingBlock: escaping
					shadowed: shadowedBag ]
			ifFalse: [
				self
					collectCapturedArgumentNamesIn: aNode receiver
					into: capturedSet
					inEscapingBlock: escaping
					shadowed: shadowedBag ].
		inlinedArgs := self inlinedBlockArgIndicesForMessage: aNode.
		aNode arguments withIndexDo: [ :arg :idx |
			(arg isBlock and: [ inlinedArgs includes: idx ])
				ifTrue: [
					self
						collectCapturedInBlock: arg
						into: capturedSet
						inEscapingBlock: escaping
						shadowed: shadowedBag ]
				ifFalse: [
					self
						collectCapturedArgumentNamesIn: arg
						into: capturedSet
						inEscapingBlock: escaping
						shadowed: shadowedBag ] ].
		^ self ].
	aNode children do: [ :child |
		self
			collectCapturedArgumentNamesIn: child
			into: capturedSet
			inEscapingBlock: escaping
			shadowed: shadowedBag ]
]

{ #category : 'analysis' }
LLVMTailRecursionPlugin >> collectCapturedInBlock: aBlockNode into: capturedSet inEscapingBlock: escaping shadowed: shadowedBag [

	| localNames |
	localNames := aBlockNode argumentNames , aBlockNode body temporaryNames.
	localNames do: [ :n | shadowedBag add: n ].
	self
		collectCapturedArgumentNamesIn: aBlockNode body
		into: capturedSet
		inEscapingBlock: escaping
		shadowed: shadowedBag.
	localNames do: [ :n | shadowedBag remove: n ]
]

{ #category : 'analysis' }
LLVMTailRecursionPlugin >> collectUsedNamesIn: aNode [

	usedNames := Set new.
	usedNames addAll: ast argumentNames.
	aNode nodesDo: [ :node |
		node isVariable ifTrue: [ usedNames add: node name ].
		node isSequence ifTrue: [ usedNames addAll: node temporaryNames ].
		node isBlock ifTrue: [ usedNames addAll: node argumentNames ] ]
]

{ #category : 'analysis' }
LLVMTailRecursionPlugin >> containsEligibleTailCallInSequence: aSequenceNode [

	^ aSequenceNode statements anySatisfy: [ :stmt |
		  self containsEligibleTailCallInStatement: stmt ]
]

{ #category : 'analysis' }
LLVMTailRecursionPlugin >> containsEligibleTailCallInStatement: aNode [

	aNode isReturn ifTrue: [
		^ self containsEligibleTailCallInTailExpr: aNode value ].
	(self isEligibleConditionalMessage: aNode) ifTrue: [
		^ aNode arguments anySatisfy: [ :arg |
			  self containsEligibleTailCallInSequence: arg body ] ].
	^ false
]

{ #category : 'analysis' }
LLVMTailRecursionPlugin >> containsEligibleTailCallInTailExpr: aNode [

	(self isSelfRecursiveSend: aNode) ifTrue: [ ^ true ].
	(self isEligibleReturnConditionalMessage: aNode) ifTrue: [
		^ aNode arguments anySatisfy: [ :arg |
			  self containsEligibleTailCallInTailSequence: arg body ] ].
	^ false
]

{ #category : 'analysis' }
LLVMTailRecursionPlugin >> containsEligibleTailCallInTailSequence: aSequenceNode [

	| stmts |
	stmts := aSequenceNode statements.
	stmts isEmpty ifTrue: [ ^ false ].
	(stmts allButLast anySatisfy: [ :s | self containsEligibleTailCallInStatement: s ])
		ifTrue: [ ^ true ].
	^ stmts last isReturn
		  ifTrue: [ self containsEligibleTailCallInTailExpr: stmts last value ]
		  ifFalse: [ self containsEligibleTailCallInTailExpr: stmts last ]
]

{ #category : 'analysis' }
LLVMTailRecursionPlugin >> containsThisContextIn: aNode [

	aNode nodesDo: [ :node |
		(node isVariable and: [ node name = #thisContext ]) ifTrue: [ ^ true ] ].
	^ false
]

{ #category : 'analysis' }
LLVMTailRecursionPlugin >> hasAnalyzedSelfVariableIn: aNode [
	"Before semantic analysis (addParsePlugin:), `self` is still an unresolved variable (isSelfVariable = false);
	after semantic analysis (addPlugin:), semantic analysis has bound `self` (isSelfVariable = true)."

	aNode nodesDo: [ :node |
		(node isVariable and: [ node name = #self and: [ node isSelfVariable ] ])
			ifTrue: [ ^ true ] ].
	^ false
]

{ #category : 'private' }
LLVMTailRecursionPlugin >> freshTempName: aPrefix [

	| candidate index |
	candidate := aPrefix.
	index := 1.
	[ usedNames includes: candidate ] whileTrue: [
		index := index + 1.
		candidate := aPrefix , '_' , index printString ].
	usedNames add: candidate.
	^ candidate
]

{ #category : 'analysis' }
LLVMTailRecursionPlugin >> inlinedBlockArgIndicesForMessage: aMessageNode [
	"Indices of arguments that Opal inlines without creating a closure object"

	| sel |
	sel := aMessageNode selector.
	(#( #ifTrue: #ifFalse: #ifNil: #ifNotNil: #and: #or: #whileTrue: #whileFalse: ) includes: sel)
		ifTrue: [ ^ #( 1 ) ].
	(#( #ifTrue:ifFalse: #ifFalse:ifTrue: #ifNil:ifNotNil: #ifNotNil:ifNil: ) includes: sel)
		ifTrue: [ ^ #( 1 2 ) ].
	^ #(  )
]

{ #category : 'testing' }
LLVMTailRecursionPlugin >> isEligibleBlock: aNode maxArgs: maxArgCount [

	^ aNode isBlock and: [ aNode arguments size <= maxArgCount ]
]

{ #category : 'testing' }
LLVMTailRecursionPlugin >> isEligibleConditionalMessage: aNode [
	"Single-shot inlined conditional messages whose literal block branches are evaluated at most once"

	| sel args |
	aNode isMessage ifFalse: [ ^ false ].
	sel := aNode selector.
	args := aNode arguments.
	(#( #ifTrue: #ifFalse: #ifNil: ) includes: sel) ifTrue: [
		^ args size = 1 and: [ self isEligibleBlock: args first maxArgs: 0 ] ].
	sel == #ifNotNil: ifTrue: [
		^ args size = 1 and: [ self isEligibleBlock: args first maxArgs: 1 ] ].
	(#( #ifTrue:ifFalse: #ifFalse:ifTrue: ) includes: sel) ifTrue: [
		^ args size = 2 and: [
			  (self isEligibleBlock: args first maxArgs: 0) and: [
				  self isEligibleBlock: args second maxArgs: 0 ] ] ].
	sel == #ifNil:ifNotNil: ifTrue: [
		^ args size = 2 and: [
			  (self isEligibleBlock: args first maxArgs: 0) and: [
				  self isEligibleBlock: args second maxArgs: 1 ] ] ].
	sel == #ifNotNil:ifNil: ifTrue: [
		^ args size = 2 and: [
			  (self isEligibleBlock: args first maxArgs: 1) and: [
				  self isEligibleBlock: args second maxArgs: 0 ] ] ].
	^ false
]

{ #category : 'testing' }
LLVMTailRecursionPlugin >> isEligibleReturnConditionalMessage: aNode [
	"Conditional or short-circuit boolean message directly under ^ whose branches are in tail position"

	(self isEligibleConditionalMessage: aNode) ifTrue: [ ^ true ].
	aNode isMessage ifFalse: [ ^ false ].
	(#( #and: #or: ) includes: aNode selector) ifTrue: [
		^ aNode arguments size = 1 and: [ self isEligibleBlock: aNode arguments first maxArgs: 0 ] ].
	^ false
]

{ #category : 'testing' }
LLVMTailRecursionPlugin >> isSelfRecursiveSend: aNode [

	^ aNode isMessage and: [
		  aNode receiver isVariable and: [
			  aNode receiver name = #self and: [
				  aNode selector == ast selector and: [
					  aNode arguments size = ast arguments size ] ] ] ]
]

{ #category : 'ast nodes' }
LLVMTailRecursionPlugin >> literalNode: aValue [

	^ self literalValueNodeClass value: aValue
]

{ #category : 'ast nodes' }
LLVMTailRecursionPlugin >> literalValueNodeClass [

	^ Smalltalk globals
		  at: #OCLiteralValueNode
		  ifAbsent: [ Smalltalk globals at: #RBLiteralValueNode ]
]

{ #category : 'ast nodes' }
LLVMTailRecursionPlugin >> message: aReceiver selector: aSelector arguments: anArray [

	^ self messageNodeClass
		  receiver: aReceiver
		  selector: (self selectorNodeClass value: aSelector)
		  arguments: anArray asOrderedCollection
]

{ #category : 'ast nodes' }
LLVMTailRecursionPlugin >> messageNodeClass [

	^ Smalltalk globals
		  at: #OCMessageNode
		  ifAbsent: [ Smalltalk globals at: #RBMessageNode ]
]

{ #category : 'ast nodes' }
LLVMTailRecursionPlugin >> selectorNodeClass [

	^ Smalltalk globals
		  at: #OCSelectorNode
		  ifAbsent: [ Smalltalk globals at: #RBSelectorNode ]
]

{ #category : 'analysis' }
LLVMTailRecursionPlugin >> pragmaModeFor: aMethodNode [
	"Answer #checked for <llvmTailRecursive> / <llvmTailRecursive: #checked>, #unchecked for <llvmTailRecursive: #unchecked>, or nil if the method did not opt in"

	(aMethodNode hasPragmaNamed: #llvmTailRecursive) ifTrue: [ ^ #checked ].
	(aMethodNode pragmaNamed: #llvmTailRecursive: ifAbsent: [ nil ]) ifNotNil: [ :pragma |
		| arg |
		pragma arguments size = 1 ifFalse: [ ^ nil ].
		arg := pragma arguments first value.
		(arg == #checked or: [ arg == #unchecked ]) ifTrue: [ ^ arg ] ].
	^ nil
]

{ #category : 'transforming' }
LLVMTailRecursionPlugin >> pushReturnIntoBlock: aBlockNode [
	"Convert [ s1. s2. expr ] into [ s1. s2. ^ expr ] (or [ ^ nil ] if empty)"

	| seq stmts newStmts |
	seq := aBlockNode body.
	stmts := seq statements.
	newStmts := stmts isEmpty
		            ifTrue: [ OrderedCollection with: (self returnNode: (self literalNode: nil)) ]
		            ifFalse: [
			            | copy |
			            copy := stmts copy asOrderedCollection.
			            copy last isReturn ifFalse: [
				            copy at: copy size put: (self returnNode: copy last) ].
			            copy ].
	^ self blockNodeClass
		  arguments: aBlockNode arguments copy
		  body: (self sequenceNodeTemporaries: seq temporaries copy statements: newStmts)
]

{ #category : 'transforming' }
LLVMTailRecursionPlugin >> pushReturnIntoConditional: aMessageNode [
	"Convert `^ cond ifTrue: [ A ] ifFalse: [ B ]` (and similar single-shot inlined conditionals / and: / or:) into a statement whose branches return directly"

	| sel recv args |
	sel := aMessageNode selector.
	recv := aMessageNode receiver.
	args := aMessageNode arguments.
	(#( #ifTrue:ifFalse: #ifFalse:ifTrue: #ifNil:ifNotNil: #ifNotNil:ifNil: ) includes: sel)
		ifTrue: [
			^ self
				  message: recv
				  selector: sel
				  arguments: {
						  self pushReturnIntoBlock: args first.
						  self pushReturnIntoBlock: args second } ].
	sel == #ifTrue: ifTrue: [
		^ self
			  message: recv
			  selector: #ifTrue:ifFalse:
			  arguments: {
					  self pushReturnIntoBlock: args first.
					  self blockNode: (self sequenceNode: { self returnNode: (self literalNode: nil) }) } ].
	sel == #ifFalse: ifTrue: [
		^ self
			  message: recv
			  selector: #ifFalse:ifTrue:
			  arguments: {
					  self pushReturnIntoBlock: args first.
					  self blockNode: (self sequenceNode: { self returnNode: (self literalNode: nil) }) } ].
	sel == #ifNil: ifTrue: [
		| valName |
		valName := self freshTempName: '__tr_val'.
		^ self
			  message: recv
			  selector: #ifNil:ifNotNil:
			  arguments: {
					  self pushReturnIntoBlock: args first.
					  self blockNodeClass
						  arguments: { self varNode: valName }
						  body: (self sequenceNode: { self returnNode: (self varNode: valName) }) } ].
	sel == #ifNotNil: ifTrue: [
		^ self
			  message: recv
			  selector: #ifNil:ifNotNil:
			  arguments: {
					  self blockNode: (self sequenceNode: { self returnNode: (self literalNode: nil) }).
					  self pushReturnIntoBlock: args first } ].
	sel == #and: ifTrue: [
		^ self
			  message: recv
			  selector: #ifTrue:ifFalse:
			  arguments: {
					  self pushReturnIntoBlock: args first.
					  self blockNode: (self sequenceNode: { self returnNode: (self literalNode: false) }) } ].
	sel == #or: ifTrue: [
		^ self
			  message: recv
			  selector: #ifTrue:ifFalse:
			  arguments: {
					  self blockNode: (self sequenceNode: { self returnNode: (self literalNode: true) }).
					  self pushReturnIntoBlock: args first } ].
	^ self returnNode: aMessageNode
]

{ #category : 'ast nodes' }
LLVMTailRecursionPlugin >> returnNode: aValueNode [

	^ self returnNodeClass value: aValueNode
]

{ #category : 'ast nodes' }
LLVMTailRecursionPlugin >> returnNodeClass [

	^ Smalltalk globals
		  at: #OCReturnNode
		  ifAbsent: [ Smalltalk globals at: #RBReturnNode ]
]

{ #category : 'transforming' }
LLVMTailRecursionPlugin >> rewriteConditionalStatement: aMessageNode shadowed: shadowedNames [
	"Rewrite receiver as non-tail expression and each branch block as a tail-capable sequence"

	| newRecv newArgs |
	newRecv := self rewriteNonTailExpression: aMessageNode receiver shadowed: shadowedNames.
	newArgs := aMessageNode arguments collect: [ :blockNode |
		           | innerShadowed newBody |
		           innerShadowed := shadowedNames copy.
		           blockNode argumentNames do: [ :n | innerShadowed add: n ].
		           blockNode body temporaryNames do: [ :n | innerShadowed add: n ].
		           newBody := self
			                      rewriteTailSequence: blockNode body
			                      shadowed: innerShadowed.
		           self blockNodeClass
			           arguments: (blockNode arguments collect: [ :a | self varNode: a name ])
			           body: newBody ].
	^ self message: newRecv selector: aMessageNode selector arguments: newArgs
]

{ #category : 'transforming' }
LLVMTailRecursionPlugin >> rewriteNonTailExpression: aNode shadowed: shadowedNames [
	"Return a fresh copy of aNode with non-shadowed references to method arguments renamed to their loop (or per-iteration) temporary names"

	| copy |
	copy := aNode copy.
	self rewriteVariableReferencesIn: copy shadowed: shadowedNames copy.
	^ copy
]

{ #category : 'transforming' }
LLVMTailRecursionPlugin >> rewriteTailSequence: aSequenceNode shadowed: shadowedNames [
	"Rewrite a sequence of statements in tail-capable position. If a statement contains a transformed tail-call and more statements follow it, guard the remaining statements with `__tr_loop ifFalse: [ ... ]` so a tail-call never falls through."

	| newStatements |
	newStatements := self
		                 rewriteTailStatements: aSequenceNode statements
		                 from: 1
		                 shadowed: shadowedNames.
	^ self
		  sequenceNodeTemporaries: (aSequenceNode temporaryNames collect: [ :n | self varNode: n ])
		  statements: newStatements
]

{ #category : 'transforming' }
LLVMTailRecursionPlugin >> rewriteTailStatements: statements from: startIndex shadowed: shadowedNames [

	| result index |
	result := OrderedCollection new.
	index := startIndex.
	[ index <= statements size ] whileTrue: [
		| stmt beforeCount rewritten hasMore |
		stmt := statements at: index.
		beforeCount := transformedCount.
		hasMore := index < statements size.
		(stmt isReturn and: [ self isSelfRecursiveSend: stmt value ])
			ifTrue: [
				result addAll: (self buildTailCallStatementsFor: stmt value shadowed: shadowedNames).
				hasMore ifTrue: [
					| rest |
					rest := self
						        rewriteTailStatements: statements
						        from: index + 1
						        shadowed: shadowedNames.
					result add: (self
							 message: (self varNode: loopVarName)
							 selector: #ifFalse:
							 arguments: { self blockNode: (self sequenceNode: rest) }).
					^ result ] ]
			ifFalse: [
				(stmt isReturn and: [
					 (self isEligibleReturnConditionalMessage: stmt value) and: [
						 self containsEligibleTailCallInTailExpr: stmt value ] ])
					ifTrue: [
						| pushed |
						pushed := self pushReturnIntoConditional: stmt value.
						rewritten := self rewriteConditionalStatement: pushed shadowed: shadowedNames.
						result add: rewritten.
						(transformedCount > beforeCount and: [ hasMore ]) ifTrue: [
							| rest |
							rest := self
								        rewriteTailStatements: statements
								        from: index + 1
								        shadowed: shadowedNames.
							result add: (self
									 message: (self varNode: loopVarName)
									 selector: #ifFalse:
									 arguments: { self blockNode: (self sequenceNode: rest) }).
							^ result ] ]
					ifFalse: [
						((self isEligibleConditionalMessage: stmt) and: [
							 self containsEligibleTailCallInStatement: stmt ])
							ifTrue: [
								rewritten := self rewriteConditionalStatement: stmt shadowed: shadowedNames.
								result add: rewritten.
								(transformedCount > beforeCount and: [ hasMore ]) ifTrue: [
									| rest |
									rest := self
										        rewriteTailStatements: statements
										        from: index + 1
										        shadowed: shadowedNames.
									result add: (self
											 message: (self varNode: loopVarName)
											 selector: #ifFalse:
											 arguments: { self blockNode: (self sequenceNode: rest) }).
									^ result ] ]
							ifFalse: [
								result add: (self rewriteNonTailExpression: stmt shadowed: shadowedNames) ] ] ].
		index := index + 1 ].
	^ result
]

{ #category : 'transforming' }
LLVMTailRecursionPlugin >> rewriteVariableReferencesIn: aNode shadowed: shadowedBag [
	"In-place rename non-shadowed argument variable reads inside a copied AST subtree"

	aNode isVariable ifTrue: [
		(shadowedBag includes: aNode name) ifFalse: [
			(self targetTempNameForArgument: aNode name) ifNotNil: [ :mapped |
				aNode name: mapped ] ].
		^ self ].
	aNode isBlock ifTrue: [
		| locals |
		locals := aNode argumentNames , aNode body temporaryNames.
		locals do: [ :n | shadowedBag add: n ].
		self rewriteVariableReferencesIn: aNode body shadowed: shadowedBag.
		locals do: [ :n | shadowedBag remove: n ].
		^ self ].
	aNode children do: [ :child |
		self rewriteVariableReferencesIn: child shadowed: shadowedBag ]
]

{ #category : 'ast nodes' }
LLVMTailRecursionPlugin >> selfNode [

	^ self variableNodeClass selfNode
]

{ #category : 'ast nodes' }
LLVMTailRecursionPlugin >> sequenceNode: aStatementCollection [

	^ self
		  sequenceNodeTemporaries: #(  )
		  statements: aStatementCollection
]

{ #category : 'ast nodes' }
LLVMTailRecursionPlugin >> sequenceNodeClass [

	^ Smalltalk globals
		  at: #OCSequenceNode
		  ifAbsent: [ Smalltalk globals at: #RBSequenceNode ]
]

{ #category : 'ast nodes' }
LLVMTailRecursionPlugin >> sequenceNodeTemporaries: aTempCollection statements: aStatementCollection [

	^ self sequenceNodeClass
		  temporaries: aTempCollection asOrderedCollection
		  statements: aStatementCollection asOrderedCollection
]

{ #category : 'private' }
LLVMTailRecursionPlugin >> targetTempNameForArgument: aName [

	^ iterArgMap
		  at: aName
		  ifAbsent: [ argMap at: aName ifAbsent: [ nil ] ]
]

{ #category : 'transforming' }
LLVMTailRecursionPlugin >> transform [

	| mode wasAnalyzed capturedArgs outerTemps outerStmts innerTemps innerStmts bodyShadowed rewrittenBodyStmts whileMsg |
	ast isMethod ifFalse: [ ^ self ].
	(#( #DoIt #DoItIn: ) includes: ast selector) ifTrue: [ ^ self ].
	mode := self pragmaModeFor: ast.
	mode ifNil: [ ^ self ].
	(self containsThisContextIn: ast) ifTrue: [ ^ self ].
	(self containsEligibleTailCallInSequence: ast body) ifFalse: [ ^ self ].

	definingClass := ast methodClass.
	checkedMode := mode == #checked.
	(checkedMode and: [ definingClass isNil or: [ definingClass isTrait ] ])
		ifTrue: [ ^ self ].

	wasAnalyzed := self hasAnalyzedSelfVariableIn: ast.
	self copyAST.
	self collectUsedNamesIn: ast.

	capturedArgs := Set new.
	self
		collectCapturedArgumentNamesIn: ast body
		into: capturedArgs
		inEscapingBlock: false
		shadowed: Bag new.

	argMap := Dictionary new.
	nextArgMap := Dictionary new.
	iterArgMap := Dictionary new.
	loopVarName := self freshTempName: '__tr_loop'.
	checkedMode ifTrue: [ canLoopVarName := self freshTempName: '__tr_canLoop' ].
	ast argumentNames do: [ :name |
		argMap at: name put: (self freshTempName: '__tr_' , name).
		nextArgMap at: name put: (self freshTempName: '__tr_next_' , name).
		(capturedArgs includes: name) ifTrue: [
			iterArgMap at: name put: (self freshTempName: '__tr_iter_' , name) ] ].

	transformedCount := 0.
	bodyShadowed := Bag new.
	ast body temporaryNames do: [ :n | bodyShadowed add: n ].
	rewrittenBodyStmts := self
		                      rewriteTailStatements: ast body statements
		                      from: 1
		                      shadowed: bodyShadowed.
	transformedCount = 0 ifTrue: [ ^ self ].

	"Outer method temporaries & initialization"
	outerTemps := OrderedCollection new.
	outerTemps add: (self varNode: loopVarName).
	checkedMode ifTrue: [ outerTemps add: (self varNode: canLoopVarName) ].
	ast argumentNames do: [ :name |
		outerTemps add: (self varNode: (argMap at: name)).
		outerTemps add: (self varNode: (nextArgMap at: name)) ].

	outerStmts := OrderedCollection new.
	checkedMode ifTrue: [ outerStmts add: self buildCanLoopInitStatement ].
	ast argumentNames do: [ :name |
		outerStmts add: (self assign: (argMap at: name) value: (self varNode: name)) ].

	"Inner loop temporaries (original method temporaries + per-iteration copies of captured args)"
	innerTemps := OrderedCollection new.
	ast argumentNames do: [ :name |
		iterArgMap at: name ifPresent: [ :iterName |
			innerTemps add: (self varNode: iterName) ] ].
	ast body temporaryNames do: [ :origTemp |
		innerTemps add: (self varNode: origTemp) ].

	innerStmts := OrderedCollection new.
	innerStmts add: (self assign: loopVarName value: (self literalNode: false)).
	ast argumentNames do: [ :name |
		iterArgMap at: name ifPresent: [ :iterName |
			innerStmts add: (self assign: iterName value: (self varNode: (argMap at: name))) ] ].
	innerStmts addAll: rewrittenBodyStmts.
	innerStmts add: (self varNode: loopVarName).

	whileMsg := self
		            message: (self blockNode:
				             (self sequenceNodeTemporaries: innerTemps statements: innerStmts))
		            selector: #whileTrue
		            arguments: #(  ).
	outerStmts add: whileMsg.
	outerStmts add: (self returnNode: self selfNode).

	ast body: (self sequenceNodeTemporaries: outerTemps statements: outerStmts).
	wasAnalyzed ifTrue: [
		ast compilationContext semanticAnalyzerClass new
			compilationContext: ast compilationContext;
			outerScope: ast scope outerScope;
			analyze: ast ]
]

{ #category : 'ast nodes' }
LLVMTailRecursionPlugin >> varNode: aName [

	^ self variableNodeClass named: aName
]

{ #category : 'ast nodes' }
LLVMTailRecursionPlugin >> variableNodeClass [

	^ Smalltalk globals
		  at: #OCVariableNode
		  ifAbsent: [ Smalltalk globals at: #RBVariableNode ]
]
