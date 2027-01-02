"
I am an opt-in OpalCompiler AST plugin (`LLVMPragmaPlugin`) that transforms `<llvmGenerator>` methods using `self yield: expr` into pure-Smalltalk, GC-safe state machines returning an `LLVMGenerator`.

Because the generated state machine uses only ordinary Smalltalk bytecodes (zero VM hooks, zero `thisContext`, zero `StackPage` slicing), `<llvmGenerator>` methods are 100% portable across Pass 1, Pass 2 Copy-and-Patch JIT, Pass 3 Offline AOT, live ORC, and WebAssembly.

Supported constructs containing `self yield: expr` (arbitrarily nested):
- Sequential statements & local temporaries;
- `ifTrue:`, `ifFalse:`, `ifTrue:ifFalse:`, `ifFalse:ifTrue:`;
- `whileTrue:`, `whileFalse:` (including multi-statement condition blocks);
- `to:do:` and `to:by:do:`;
- Early `^ expr` termination (marks the generator exhausted).

Loop variables and block temporaries keep one variable for the whole generator, except those that a closure (a block that Opal does not inline) uses: each iteration gets its own, as in plain Pharo, so the blocks of `1 to: 3 do: [ :i | self yield: [ i ] ]` answer 1, 2 and 3 also after the generator has gone on. A temporary of a block that contains a `self yield:` is nil each time the block starts; do not rely on the value of an earlier iteration.

If a step raises an error that unwinds it, the generator is finished, like a `Generator` of Pharo: `next` answers nil and `atEnd` true, and the statements before the error do not run again until `reset`.

Non-yielding expressions, loops, and blocks inside a `<llvmGenerator>` method are kept inline verbatim without state-machine overhead.
"
Class {
	#name : 'LLVMGeneratorPlugin',
	#superclass : 'LLVMPragmaPlugin',
	#instVars : [
		'usedNames',
		'hoistedTemps',
		'stateVarName',
		'valVarName',
		'doneVarName',
		'genArgName',
		'blocks',
		'nextStateId',
		'entryStatements',
		'capturedLocals',
		'holderNames',
		'hasError'
	],
	#category : 'LLVM-Compiler',
	#package : 'LLVM-Compiler'
}

{ #category : 'accessing' }
LLVMGeneratorPlugin class >> defaultPriority [

	^ 95
]

{ #category : 'testing' }
LLVMGeneratorPlugin class >> isGeneratorMethod: aCompiledMethod [

	^ aCompiledMethod pragmas anySatisfy: [ :p | p selector == #llvmGenerator ]
]

{ #category : 'accessing' }
LLVMGeneratorPlugin class >> pragmaSelectors [

	^ #( #llvmGenerator )
]

{ #category : 'transforming' }
LLVMGeneratorPlugin >> transform [

	| genPragmas exitState entryState dispatchLoop stepSeq stepBlock factorySeq factoryBlock returnStmt |
	ast isMethod ifFalse: [ ^ self ].
	(#( #DoIt #DoItIn: ) includes: ast selector) ifTrue: [ ^ self ].

	genPragmas := self pragmasNamedAnyOf: self class pragmaSelectors in: ast.
	genPragmas isEmpty ifTrue: [ ^ self ].

	genPragmas size > 1 ifTrue: [
		self signalCompileError: 'Duplicate <llvmGenerator> pragma' on: genPragmas second.
		^ self ].
	ast isPrimitive ifTrue: [
		self
			signalCompileError: 'Cannot mark primitive method with <llvmGenerator>'
			on: genPragmas first.
		^ self ].
	(self containsThisContextIn: ast body) ifTrue: [
		self
			signalCompileError: '<llvmGenerator> methods cannot reference thisContext'
			on: genPragmas first.
		^ self ].

	usedNames := Set new.
	self
		collectLocalDeclaredNamesIn: ast
		forBehavior: ast methodClass
		into: usedNames.
	hoistedTemps := OrderedCollection new.
	blocks := OrderedCollection new.
	nextStateId := 0.
	entryStatements := Dictionary new.
	capturedLocals := OrderedCollection new.
	holderNames := Set new.
	hasError := false.

	stateVarName := self freshNamePrefixed: '__gen_state'.
	valVarName := self freshNamePrefixed: '__gen_val'.
	doneVarName := self freshNamePrefixed: '__gen_done'.
	genArgName := self freshNamePrefixed: '__gen'.

	ast body temporaryNames do: [ :tn | hoistedTemps add: tn asSymbol ].

	entryState := self allocateState.
	exitState := self allocateState.
	self
		lowerStatements: ast body statements
		startingIn: entryState
		fallthroughTo: exitState
		renames: Dictionary new.

	hasError ifTrue: [ ^ self ].

	"Exit state marks exhausted (-1) and exits step loop."
	self emitToState: exitState statement: (self assign: stateVarName value: (self literalNode: -1)).
	self emitToState: exitState statement: (self assign: doneVarName value: (self literalNode: true)).

	dispatchLoop := self buildDispatchLoop.
	stepSeq := self sequenceNode: {
			           self assign: doneVarName value: (self literalNode: false).
			           dispatchLoop.
			           self
				           message: (self
						            message: (self varNode: stateVarName)
						            selector: #=
						            arguments: { self literalNode: -1 })
				           selector: #ifTrue:ifFalse:
				           arguments: {
						           self blockNode: (self sequenceNode: {
								            self
									            message: (self varNode: genArgName)
									            selector: #markExhausted
									            arguments: #(  ) }).
						           self blockNode: (self sequenceNode: {
								            self
									            message: (self varNode: genArgName)
									            selector: #yieldValue:
									            arguments: { self varNode: valVarName }.
								            self assign: valVarName value: (self literalNode: nil) }) } }.
	stepBlock := self blockNodeClass
		             arguments: { self varNode: genArgName }
		             body: stepSeq.

	factorySeq := self
		              sequenceNodeTemporaries:
			              (({ stateVarName. valVarName. doneVarName } , hoistedTemps) collect: [ :n |
				               self varNode: n ])
		              statements: {
				              self assign: stateVarName value: (self literalNode: 0).
				              stepBlock }.
	factoryBlock := self blockNode: factorySeq.

	returnStmt := self returnNode: (self
			               message: (self varNode: #LLVMGenerator)
			               selector: #factoryBlock:
			               arguments: { factoryBlock }).
	ast body: (self sequenceNode: { returnStmt })
]

{ #category : 'private - cfg' }
LLVMGeneratorPlugin >> allocateState [

	| id |
	id := nextStateId.
	nextStateId := nextStateId + 1.
	blocks add: OrderedCollection new.
	^ id
]

{ #category : 'private - cfg' }
LLVMGeneratorPlugin >> buildDispatchChainFrom: stateIndex [

	| blockNode |
	blockNode := self blockNode: (self buildSequenceForState: stateIndex).
	stateIndex = (blocks size - 1) ifTrue: [
		^ self
			  message: (self
					   message: (self varNode: stateVarName)
					   selector: #=
					   arguments: { self literalNode: stateIndex })
			  selector: #ifTrue:ifFalse:
			  arguments: {
					  blockNode.
					  self blockNode: (self sequenceNode: {
							   self assign: stateVarName value: (self literalNode: -1).
							   self assign: doneVarName value: (self literalNode: true) }) } ].
	^ self
		  message: (self
				   message: (self varNode: stateVarName)
				   selector: #=
				   arguments: { self literalNode: stateIndex })
		  selector: #ifTrue:ifFalse:
		  arguments: {
				  blockNode.
				  self blockNode: (self sequenceNode: { self buildDispatchChainFrom: stateIndex + 1 }) }
]

{ #category : 'private - cfg' }
LLVMGeneratorPlugin >> buildDispatchLoop [

	| condBlock bodyBlock |
	condBlock := self blockNode: (self sequenceNode: {
			              self
				              message: (self varNode: doneVarName)
				              selector: #not
				              arguments: #(  ) }).
	bodyBlock := self blockNode: (self sequenceNode: { self buildDispatchChainFrom: 0 }).
	^ self message: condBlock selector: #whileTrue: arguments: { bodyBlock }
]

{ #category : 'private - analysis' }
LLVMGeneratorPlugin >> containsYieldOrReturnIn: aNode [

	aNode ifNil: [ ^ false ].
	aNode nodesDo: [ :n |
		(n isReturn or: [ self isYieldMessage: n ]) ifTrue: [ ^ true ] ].
	^ false
]

{ #category : 'private - analysis' }
LLVMGeneratorPlugin >> containsYieldIn: aNode [

	aNode ifNil: [ ^ false ].
	aNode nodesDo: [ :n |
		(self isYieldMessage: n) ifTrue: [ ^ true ] ].
	^ false
]

{ #category : 'private - cfg' }
LLVMGeneratorPlugin >> emitJumpFrom: stateId to: targetStateId [

	self emitToState: stateId statement: (self assign: stateVarName value: (self literalNode: targetStateId))
]

{ #category : 'private - cfg' }
LLVMGeneratorPlugin >> emitToState: stateId statement: aNode [

	(blocks at: stateId + 1) add: aNode
]

{ #category : 'private - naming' }
LLVMGeneratorPlugin >> freshNamePrefixed: prefixString [

	| idx candidate |
	candidate := prefixString asSymbol.
	idx := 0.
	[ usedNames includes: candidate ] whileTrue: [
		idx := idx + 1.
		candidate := (prefixString , '_' , idx asString) asSymbol ].
	usedNames add: candidate.
	^ candidate
]

{ #category : 'private - naming' }
LLVMGeneratorPlugin >> hoistBlockTemporaries: aBlockNode intoRenames: baseRenames initInState: stateId [

	| newRenames captured |
	newRenames := baseRenames copy.
	captured := self namesCapturedIn: aBlockNode body.
	aBlockNode body temporaryNames do: [ :tn |
		| origSym freshSym |
		origSym := tn asSymbol.
		freshSym := self freshNamePrefixed: '__gen_t_' , origSym asString.
		hoistedTemps add: freshSym.
		(captured includes: origSym)
			ifTrue: [
				| localSym |
				localSym := self localNameFor: origSym copying: freshSym.
				holderNames add: localSym.
				newRenames at: origSym put: localSym.
				(entryStatements at: stateId ifAbsentPut: [ OrderedCollection new ]) add:
					(self assign: freshSym value: (self dynamicArrayNode: { self literalNode: nil })) ]
			ifFalse: [
				newRenames at: origSym put: freshSym.
				self emitToState: stateId statement: (self assign: freshSym value: (self literalNode: nil)) ] ].
	^ newRenames
]

{ #category : 'private - analysis' }
LLVMGeneratorPlugin >> isYieldMessage: aNode [

	^ aNode isMessage
		  and: [ aNode selector == #yield:
		  and: [ aNode receiver isVariable and: [ aNode receiver name = #self ] ] ]
]

{ #category : 'private - lowering' }
LLVMGeneratorPlugin >> lowerConditionalMessage: msgNode inState: curState nextState: afterState renames: renames [

	| sel condExpr thenBlk elseBlk thenState elseState |
	sel := msgNode selector.
	condExpr := self rewriteVariablesIn: msgNode receiver using: renames.
	(self containsYieldOrReturnIn: condExpr) ifTrue: [
		hasError := true.
		self signalCompileError: 'self yield: and ^ are not supported inside conditional receiver expressions' on: msgNode receiver.
		^ curState ].

	sel == #ifTrue: ifTrue: [
		thenBlk := msgNode arguments first.
		thenBlk isBlock ifFalse: [ ^ self failUnsupportedYieldOn: msgNode ].
		thenState := self allocateState.
		self emitToState: curState statement: (self
				 message: condExpr
				 selector: #ifTrue:ifFalse:
				 arguments: {
						 self blockNode: (self sequenceNode: { self assign: stateVarName value: (self literalNode: thenState) }).
						 self blockNode: (self sequenceNode: { self assign: stateVarName value: (self literalNode: afterState) }) }).
		self lowerBlockBody: thenBlk startingIn: thenState fallthroughTo: afterState renames: renames.
		^ afterState ].

	sel == #ifFalse: ifTrue: [
		elseBlk := msgNode arguments first.
		elseBlk isBlock ifFalse: [ ^ self failUnsupportedYieldOn: msgNode ].
		elseState := self allocateState.
		self emitToState: curState statement: (self
				 message: condExpr
				 selector: #ifTrue:ifFalse:
				 arguments: {
						 self blockNode: (self sequenceNode: { self assign: stateVarName value: (self literalNode: afterState) }).
						 self blockNode: (self sequenceNode: { self assign: stateVarName value: (self literalNode: elseState) }) }).
		self lowerBlockBody: elseBlk startingIn: elseState fallthroughTo: afterState renames: renames.
		^ afterState ].

	(sel == #ifTrue:ifFalse: or: [ sel == #ifFalse:ifTrue: ]) ifTrue: [
		thenBlk := sel == #ifTrue:ifFalse:
			           ifTrue: [ msgNode arguments first ]
			           ifFalse: [ msgNode arguments second ].
		elseBlk := sel == #ifTrue:ifFalse:
			           ifTrue: [ msgNode arguments second ]
			           ifFalse: [ msgNode arguments first ].
		(thenBlk isBlock and: [ elseBlk isBlock ]) ifFalse: [ ^ self failUnsupportedYieldOn: msgNode ].
		thenState := self allocateState.
		elseState := self allocateState.
		self emitToState: curState statement: (self
				 message: condExpr
				 selector: #ifTrue:ifFalse:
				 arguments: {
						 self blockNode: (self sequenceNode: { self assign: stateVarName value: (self literalNode: thenState) }).
						 self blockNode: (self sequenceNode: { self assign: stateVarName value: (self literalNode: elseState) }) }).
		self lowerBlockBody: thenBlk startingIn: thenState fallthroughTo: afterState renames: renames.
		self lowerBlockBody: elseBlk startingIn: elseState fallthroughTo: afterState renames: renames.
		^ afterState ].

	^ self failUnsupportedYieldOn: msgNode
]

{ #category : 'private - lowering' }
LLVMGeneratorPlugin >> lowerBlockBody: aBlockNode startingIn: startState fallthroughTo: targetState renames: baseRenames [

	| subRenames |
	subRenames := self
		              hoistBlockTemporaries: aBlockNode
		              intoRenames: baseRenames
		              initInState: startState.
	self
		lowerStatements: aBlockNode body statements
		startingIn: startState
		fallthroughTo: targetState
		renames: subRenames
]

{ #category : 'private - lowering' }
LLVMGeneratorPlugin >> lowerStatement: stmt inState: curState nextState: afterState renames: renames [
	"Lower one statement inside curState, transferring control to afterState (or -1 on early return)."

	| isYield |
	stmt isReturn ifTrue: [
		| valNode |
		valNode := stmt value.
		(self containsYieldOrReturnIn: valNode) ifTrue: [
			^ self failUnsupportedYieldOn: stmt ].
		self emitToState: curState statement: (self rewriteVariablesIn: valNode using: renames).
		self emitToState: curState statement: (self assign: stateVarName value: (self literalNode: -1)).
		self emitToState: curState statement: (self assign: doneVarName value: (self literalNode: true)).
		^ afterState ].

	isYield := self isYieldMessage: stmt.
	isYield ifTrue: [
		| expr |
		expr := stmt arguments first.
		(self containsYieldOrReturnIn: expr) ifTrue: [
			^ self failUnsupportedYieldOn: expr ].
		self emitToState: curState statement: (self assign: valVarName value: (self rewriteVariablesIn: expr using: renames)).
		self emitToState: curState statement: (self assign: stateVarName value: (self literalNode: afterState)).
		self emitToState: curState statement: (self assign: doneVarName value: (self literalNode: true)).
		^ afterState ].

	(self containsYieldOrReturnIn: stmt) ifFalse: [
		self emitToState: curState statement: (self rewriteVariablesIn: stmt using: renames).
		^ curState ].

	stmt isMessage ifTrue: [
		| sel |
		sel := stmt selector.
		(#( #ifTrue: #ifFalse: #ifTrue:ifFalse: #ifFalse:ifTrue: ) identityIncludes: sel) ifTrue: [
			^ self lowerConditionalMessage: stmt inState: curState nextState: afterState renames: renames ].
		(#( #whileTrue: #whileFalse: ) identityIncludes: sel) ifTrue: [
			^ self lowerWhileMessage: stmt inState: curState nextState: afterState renames: renames ].
		(#( #to:do: #to:by:do: ) identityIncludes: sel) ifTrue: [
			^ self lowerToDoMessage: stmt inState: curState nextState: afterState renames: renames ] ].

	^ self failUnsupportedYieldOn: stmt
]

{ #category : 'private - lowering' }
LLVMGeneratorPlugin >> lowerStatements: stmtList startingIn: startState fallthroughTo: fallthroughState renames: renames [

	| curState terminated |
	curState := startState.
	terminated := false.
	stmtList withIndexDo: [ :stmt :idx |
		terminated ifFalse: [
			| isLast needsSplit nextSt |
			isLast := idx = stmtList size.
			needsSplit := self containsYieldOrReturnIn: stmt.
			needsSplit
				ifTrue: [
					nextSt := isLast
						          ifTrue: [ fallthroughState ]
						          ifFalse: [ self allocateState ].
					curState := self
						            lowerStatement: stmt
						            inState: curState
						            nextState: nextSt
						            renames: renames.
					stmt isReturn ifTrue: [ terminated := true ] ]
				ifFalse: [
					self emitToState: curState statement: (self rewriteVariablesIn: stmt using: renames) ] ] ].
	(terminated not and: [ curState ~= fallthroughState ]) ifTrue: [
		self emitJumpFrom: curState to: fallthroughState ]
]

{ #category : 'private - lowering' }
LLVMGeneratorPlugin >> lowerToDoMessage: msgNode inState: curState nextState: afterState renames: renames [

	| sel hasBy startExpr stopExpr stepExpr bodyBlk loopVarSym freshIdx limVar stepVar condState bodyState incState subRenames condExpr |
	sel := msgNode selector.
	hasBy := sel == #to:by:do:.
	startExpr := msgNode receiver.
	stopExpr := msgNode arguments first.
	stepExpr := hasBy
		            ifTrue: [ msgNode arguments second ]
		            ifFalse: [ self literalNode: 1 ].
	bodyBlk := hasBy
		           ifTrue: [ msgNode arguments third ]
		           ifFalse: [ msgNode arguments second ].

	((self containsYieldOrReturnIn: startExpr)
		 or: [ (self containsYieldOrReturnIn: stopExpr)
		 or: [ (self containsYieldOrReturnIn: stepExpr)
		 or: [ bodyBlk isBlock not or: [ bodyBlk arguments size ~= 1 ] ] ] ]) ifTrue: [
		^ self failUnsupportedYieldOn: msgNode ].

	loopVarSym := bodyBlk arguments first name asSymbol.
	freshIdx := self freshNamePrefixed: '__gen_i_' , loopVarSym asString.
	limVar := self freshNamePrefixed: '__gen_lim'.
	hoistedTemps add: freshIdx; add: limVar.
	hasBy ifTrue: [
		stepVar := self freshNamePrefixed: '__gen_step'.
		hoistedTemps add: stepVar ].

	self emitToState: curState statement: (self assign: freshIdx value: (self rewriteVariablesIn: startExpr using: renames)).
	self emitToState: curState statement: (self assign: limVar value: (self rewriteVariablesIn: stopExpr using: renames)).
	hasBy ifTrue: [
		self emitToState: curState statement: (self assign: stepVar value: (self rewriteVariablesIn: stepExpr using: renames)) ].

	condState := self allocateState.
	bodyState := self allocateState.
	incState := self allocateState.
	self emitJumpFrom: curState to: condState.

	condExpr := hasBy
		            ifTrue: [
			            self
				            message: (self
						             message: (self varNode: stepVar)
						             selector: #>=
						             arguments: { self literalNode: 0 })
				            selector: #ifTrue:ifFalse:
				            arguments: {
						            self blockNode: (self sequenceNode: {
								             self message: (self varNode: freshIdx) selector: #<= arguments: { self varNode: limVar } }).
						            self blockNode: (self sequenceNode: {
								             self message: (self varNode: freshIdx) selector: #>= arguments: { self varNode: limVar } }) } ]
		            ifFalse: [
			            self message: (self varNode: freshIdx) selector: #<= arguments: { self varNode: limVar } ].

	self emitToState: condState statement: (self
			 message: condExpr
			 selector: #ifTrue:ifFalse:
			 arguments: {
					 self blockNode: (self sequenceNode: { self assign: stateVarName value: (self literalNode: bodyState) }).
					 self blockNode: (self sequenceNode: { self assign: stateVarName value: (self literalNode: afterState) }) }).

	subRenames := renames copy.
	subRenames
		at: loopVarSym
		put: (((self namesCapturedIn: bodyBlk body) includes: loopVarSym)
			ifTrue: [ self localNameFor: loopVarSym copying: freshIdx ]
			ifFalse: [ freshIdx ]).
	self lowerBlockBody: bodyBlk startingIn: bodyState fallthroughTo: incState renames: subRenames.

	self emitToState: incState statement: (self
			 assign: freshIdx
			 value: (self
					  message: (self varNode: freshIdx)
					  selector: #+
					  arguments: { hasBy ifTrue: [ self varNode: stepVar ] ifFalse: [ self literalNode: 1 ] })).
	self emitJumpFrom: incState to: condState.
	^ afterState
]

{ #category : 'private - lowering' }
LLVMGeneratorPlugin >> lowerWhileMessage: msgNode inState: curState nextState: afterState renames: renames [

	| condBlk bodyBlk condStmts condExpr condState bodyState wantTrue trueTarget falseTarget condRenames |
	condBlk := msgNode receiver.
	bodyBlk := msgNode arguments first.
	(condBlk isBlock and: [ bodyBlk isBlock ]) ifFalse: [ ^ self failUnsupportedYieldOn: msgNode ].
	(self containsYieldOrReturnIn: condBlk) ifTrue: [ ^ self failUnsupportedYieldOn: condBlk ].

	condState := self allocateState.
	bodyState := self allocateState.
	self emitJumpFrom: curState to: condState.

	condRenames := self
		               hoistBlockTemporaries: condBlk
		               intoRenames: renames
		               initInState: condState.
	condStmts := condBlk body statements.
	condStmts isEmpty ifTrue: [ ^ self failUnsupportedYieldOn: condBlk ].
	1 to: condStmts size - 1 do: [ :i |
		self emitToState: condState statement: (self rewriteVariablesIn: (condStmts at: i) using: condRenames) ].
	condExpr := self rewriteVariablesIn: condStmts last using: condRenames.

	wantTrue := msgNode selector == #whileTrue:.
	trueTarget := wantTrue ifTrue: [ bodyState ] ifFalse: [ afterState ].
	falseTarget := wantTrue ifTrue: [ afterState ] ifFalse: [ bodyState ].
	self emitToState: condState statement: (self
			 message: condExpr
			 selector: #ifTrue:ifFalse:
			 arguments: {
					 self blockNode: (self sequenceNode: { self assign: stateVarName value: (self literalNode: trueTarget) }).
					 self blockNode: (self sequenceNode: { self assign: stateVarName value: (self literalNode: falseTarget) }) }).

	self lowerBlockBody: bodyBlk startingIn: bodyState fallthroughTo: condState renames: renames.
	^ afterState
]

{ #category : 'private - error' }
LLVMGeneratorPlugin >> failUnsupportedYieldOn: aNode [

	hasError := true.
	self
		signalCompileError: 'self yield: is only supported as a statement or inside ifTrue:/ifFalse:/whileTrue:/whileFalse:/to:do:/to:by:do: blocks in <llvmGenerator> methods'
		on: aNode.
	^ 0
]

{ #category : 'private - cfg' }
LLVMGeneratorPlugin >> buildSequenceForState: stateIndex [
	"The statements of the state, after the new holders of the block that starts here and the local copies (see localNameFor:copying:) that the statements use"

	| stmts used |
	stmts := blocks at: stateIndex + 1.
	used := capturedLocals select: [ :assoc |
		        stmts anySatisfy: [ :stmt | stmt allChildren anySatisfy: [ :node |
				        node isVariable and: [ node name asSymbol == assoc key ] ] ] ].
	^ self
		  sequenceNodeTemporaries: (used collect: [ :assoc | self varNode: assoc key ])
		  statements: (entryStatements at: stateIndex ifAbsent: [ #(  ) ]) asArray
			  , (used collect: [ :assoc | self assign: assoc key value: (self varNode: assoc value) ]) asArray
			  , stmts asArray
]

{ #category : 'private - naming' }
LLVMGeneratorPlugin >> localNameFor: aSymbol copying: aHoistedName [
	"A closure uses the loop variable or block temporary aSymbol, so each iteration needs a variable of its own, but aHoistedName is one variable for the whole generator. Answer the name of a local variable that each state declares in its own block, which Opal allocates again each time the state runs, and that copies aHoistedName when the state starts. A loop variable does not change during an iteration, so its value can be copied. For a temporary, aHoistedName has an Array with its value (the holder), new for each iteration, that all states and closures of the iteration share."

	| localSym |
	localSym := self freshNamePrefixed: '__gen_l_' , aSymbol asString.
	capturedLocals add: localSym -> aHoistedName.
	^ localSym
]

{ #category : 'private - naming' }
LLVMGeneratorPlugin >> rewriteVariablesIn: aNode using: renameDict [
	^ self accessHoldersIn: (self renameVariablesIn: aNode copy using: renameDict)
]

{ #category : 'private - naming' }
LLVMGeneratorPlugin >> accessHoldersIn: aNode [
	"Answer aNode with each use of a variable in holderNames replaced by an access to its holder"

	holderNames isEmpty ifTrue: [ ^ aNode ].
	aNode isVariable ifTrue: [
		^ (holderNames includes: aNode name asSymbol)
			  ifTrue: [ self message: aNode selector: #at: arguments: { self literalNode: 1 } ]
			  ifFalse: [ aNode ] ].
	aNode isAssignment ifTrue: [
		aNode value: (self accessHoldersIn: aNode value).
		^ (holderNames includes: aNode variable name asSymbol)
			  ifTrue: [
				  self
					  message: (self varNode: aNode variable name)
					  selector: #at:put:
					  arguments: { self literalNode: 1. aNode value } ]
			  ifFalse: [ aNode ] ].
	aNode isCascade ifTrue: [
		| receiver |
		receiver := self accessHoldersIn: aNode receiver.
		aNode messages do: [ :message |
			message
				receiver: receiver;
				arguments: (message arguments collect: [ :each | self accessHoldersIn: each ]) ].
		^ aNode ].
	aNode isMessage ifTrue: [
		^ aNode
			  receiver: (self accessHoldersIn: aNode receiver);
			  arguments: (aNode arguments collect: [ :each | self accessHoldersIn: each ]);
			  yourself ].
	aNode isBlock ifTrue: [
		self accessHoldersIn: aNode body.
		^ aNode ].
	(aNode isSequence or: [ aNode isDynamicArray ]) ifTrue: [
		^ aNode
			  statements: (aNode statements collect: [ :each | self accessHoldersIn: each ]);
			  yourself ].
	aNode isReturn ifTrue: [ aNode value: (self accessHoldersIn: aNode value) ].
	^ aNode
]
