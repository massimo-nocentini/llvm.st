"
I am an opt-in OpalCompiler AST parse-transform plugin (`LLVMPragmaPlugin`) that lowers lexically non-escaping `[ :k | ... ] callcc` expressions inside `<llvmCallCC>`-annotated methods directly into zero-closure, zero-send SistaV1 structured control flow.

Priority: `105` (runs after `LLVMInlineSelfPlugin` at `110`, and before `LLVMTailRecursionPlugin` at `100`, `LLVMGeneratorPlugin` at `95`, `LLVMAOTPragmaPlugin` at `90`, and `LLVMJitPragmaPlugin` at `85`, so `<llvmInlineSelf:>`, `<llvmTailRecursive>`, `<llvmGenerator>`, and `<llvmAot>` compose cleanly with `<llvmCallCC>`).

```smalltalk
searchAndScore: bytes target: target
	<llvmAot>
	<llvmCallCC>
	| idx |
	idx := [ :k |
		1 to: bytes size do: [ :i |
			(bytes at: i) = target ifTrue: [ k value: i ] ].
		-1 ] callcc.
	^ idx
```

## Soundness & Fallback Semantics

A candidate `[ :k | body ] callcc` expression in a `<llvmCallCC>` method is lowered inline if and only if:
1. `body` does not reference `thisContext`; and
2. every non-shadowed reference to `k` inside `body` appears strictly as the receiver of `k value: argExpr`, `k cull: argExpr`, or `k value` (equivalent to `k value: nil`), and is enclosed only within Opal-inlined control-flow blocks (`ifTrue:`, `ifFalse:`, `ifTrue:ifFalse:`, `ifFalse:ifTrue:`, `ifNil:`, `ifNotNil:`, `ifNil:ifNotNil:`, `ifNotNil:ifNil:`, `and:`, `or:`, `whileTrue:`, `whileFalse:`, `whileTrue`, `whileFalse`, `to:do:`, `to:by:do:`, `timesRepeat:`).

Because lowered `callcc` sites compile directly to local structured jumps (and LLVM SSA `br` + `phi` in Pass 3 Offline AOT / live ORC) with zero heap closure allocation and zero `StackPage` copying, lowered sites do not install a runtime `DelimccPrompt` (`#reset`). Whenever `k` may escape (e.g. stored in a variable, returned, passed as an argument) or crosses a non-inlined closure (`do:`, `collect:`, `ensure:`, `ifCurtailed:`, `on:do:`) or `body` touches `thisContext`, I leave that `[ :k | ... ] callcc` send verbatim so runtime `BlockClosure>>#callcc` (`Delimcc`) executes with full multi-shot / unwind semantics, while still lowering any inner eligible `callcc` expressions.
"
Class {
	#name : 'LLVMCallCCPlugin',
	#superclass : 'LLVMPragmaPlugin',
	#instVars : [
		'usedNames',
		'transformedCount',
		'activeKName',
		'activeDoneVar',
		'activeResVar',
		'activeTemps'
	],
	#category : 'LLVM-Compiler',
	#package : 'LLVM-Compiler'
}

{ #category : 'accessing' }
LLVMCallCCPlugin class >> defaultPriority [

	^ 105
]

{ #category : 'testing' }
LLVMCallCCPlugin class >> isCallCCMethod: aCompiledMethod [
	"Answer true iff aCompiledMethod is a non-primitive method carrying a single valid <llvmCallCC> pragma"

	| matching |
	aCompiledMethod isPrimitive ifTrue: [ ^ false ].
	matching := aCompiledMethod pragmas select: [ :p | p selector == #llvmCallCC ].
	^ matching size = 1
]

{ #category : 'accessing' }
LLVMCallCCPlugin class >> pragmaSelectors [

	^ #( #llvmCallCC )
]

{ #category : 'private - analysis' }
LLVMCallCCPlugin >> collectUsedNamesIn: aMethodNode [

	usedNames := Set new.
	self
		collectLocalDeclaredNamesIn: aMethodNode
		forBehavior: aMethodNode methodClass
		into: usedNames.
	aMethodNode nodesDo: [ :node |
		node isVariable ifTrue: [ usedNames add: node name asSymbol ] ]
]

{ #category : 'private - analysis' }
LLVMCallCCPlugin >> containsCandidateCallCCShapeIn: aNode [

	aNode nodesDo: [ :node |
		(self hasCallCCMessageShape: node) ifTrue: [ ^ true ] ].
	^ false
]

{ #category : 'private - analysis' }
LLVMCallCCPlugin >> containsReferencesTo: targetSym in: aNode shadowed: shadowedSet [

	aNode ifNil: [ ^ false ].
	(shadowedSet includes: targetSym) ifTrue: [ ^ false ].
	aNode isVariable ifTrue: [ ^ aNode name asSymbol == targetSym ].
	aNode isBlock ifTrue: [
		((aNode argumentNames anySatisfy: [ :n | n asSymbol == targetSym ]) or: [
			 aNode body temporaryNames anySatisfy: [ :n | n asSymbol == targetSym ] ])
			ifTrue: [ ^ false ].
		^ aNode body statements anySatisfy: [ :s |
			  self containsReferencesTo: targetSym in: s shadowed: shadowedSet ] ].
	aNode isSequence ifTrue: [
		(aNode temporaryNames anySatisfy: [ :n | n asSymbol == targetSym ])
			ifTrue: [ ^ false ].
		^ aNode statements anySatisfy: [ :s |
			  self containsReferencesTo: targetSym in: s shadowed: shadowedSet ] ].
	aNode isCascade ifTrue: [
		(self containsReferencesTo: targetSym in: aNode receiver shadowed: shadowedSet)
			ifTrue: [ ^ true ].
		^ aNode messages anySatisfy: [ :m |
			  m arguments anySatisfy: [ :arg |
				  self containsReferencesTo: targetSym in: arg shadowed: shadowedSet ] ] ].
	^ aNode children anySatisfy: [ :child |
		  self containsReferencesTo: targetSym in: child shadowed: shadowedSet ]
]

{ #category : 'ast nodes' }
LLVMCallCCPlugin >> dynamicArrayNode: aStatementCollection [

	^ self dynamicArrayNodeClass statements: aStatementCollection asOrderedCollection
]

{ #category : 'ast nodes' }
LLVMCallCCPlugin >> dynamicArrayNodeClass [

	^ Smalltalk globals
		  at: #OCArrayNode
		  ifAbsent: [ Smalltalk globals at: #RBArrayNode ]
]

{ #category : 'private - lowering' }
LLVMCallCCPlugin >> ensureInlinedBlockTempsResetIn: aNode [
	"When an inlined conditional or loop block inside a lowered callcc body declares local temporaries, explicitly initialize them to nil on block entry so re-executing the callcc site inside an outer loop observes fresh nil bindings."

	aNode isNil ifTrue: [ ^ aNode ].
	aNode isBlock ifTrue: [ ^ aNode ].
	aNode isMessage ifTrue: [
		(self isAllowedInlinedConditionalMessage: aNode) ifTrue: [
			self ensureInlinedBlockTempsResetIn: aNode receiver.
			aNode arguments do: [ :blk | self resetSequenceTemporariesIn: blk ].
			^ aNode ].
		(self isAllowedInlinedLoopMessage: aNode) ifTrue: [
			aNode receiver isBlock
				ifTrue: [ self resetSequenceTemporariesIn: aNode receiver ]
				ifFalse: [ self ensureInlinedBlockTempsResetIn: aNode receiver ].
			aNode arguments do: [ :arg |
				arg isBlock
					ifTrue: [ self resetSequenceTemporariesIn: arg ]
					ifFalse: [ self ensureInlinedBlockTempsResetIn: arg ] ].
			^ aNode ] ].
	aNode isCascade ifTrue: [
		self ensureInlinedBlockTempsResetIn: aNode receiver.
		aNode messages do: [ :m |
			m arguments do: [ :arg | self ensureInlinedBlockTempsResetIn: arg ] ].
		^ aNode ].
	aNode children do: [ :c | self ensureInlinedBlockTempsResetIn: c ].
	^ aNode
]

{ #category : 'private - lowering' }
LLVMCallCCPlugin >> resetSequenceTemporariesIn: aBlockNode [

	| seq resetStmts |
	seq := aBlockNode body.
	seq statements do: [ :s | self ensureInlinedBlockTempsResetIn: s ].
	seq temporaries isEmpty ifFalse: [
		resetStmts := (seq temporaryNames collect: [ :tn |
			               self assign: tn value: (self literalNode: nil) ]) asOrderedCollection.
		resetStmts addAll: seq statements.
		seq statements: resetStmts ]
]

{ #category : 'private - naming' }
LLVMCallCCPlugin >> freshTempName: aPrefix [

	| candidate index |
	candidate := aPrefix asSymbol.
	index := 1.
	[ usedNames includes: candidate ] whileTrue: [
		index := index + 1.
		candidate := (aPrefix , '_' , index printString) asSymbol ].
	usedNames add: candidate.
	^ candidate asString
]

{ #category : 'private - lowering' }
LLVMCallCCPlugin >> guardNotDoneAndThen: aBooleanExprNode [
	"Build `activeDoneVar ifTrue: [ false ] ifFalse: [ aBooleanExprNode ]`, which Opal compiles to direct conditional jumps with zero sends."

	^ self
		  message: (self varNode: activeDoneVar)
		  selector: #ifTrue:ifFalse:
		  arguments: {
				  self blockNode: (self sequenceNode: { self literalNode: false }).
				  self blockNode: (self sequenceNode: { aBooleanExprNode }) }
]

{ #category : 'private - analysis' }
LLVMCallCCPlugin >> hasCallCCMessageShape: aNode [

	^ aNode isMessage and: [
		  aNode isCascaded not and: [
			  aNode selector == #callcc and: [
				  aNode arguments isEmpty and: [
					  aNode receiver isBlock and: [
						  aNode receiver arguments size = 1 ] ] ] ] ]
]

{ #category : 'private - analysis' }
LLVMCallCCPlugin >> isAllowedInlinedConditionalMessage: aNode [
	"Answer true iff aNode is an Opal-inlined conditional or short-circuit boolean message whose block arguments never allocate a closure."

	| sel args |
	aNode isMessage ifFalse: [ ^ false ].
	aNode isCascaded ifTrue: [ ^ false ].
	aNode receiver isBlock ifTrue: [ ^ false ].
	sel := aNode selector.
	args := aNode arguments.
	(#( #ifTrue: #ifFalse: #ifNil: #and: #or: ) includes: sel) ifTrue: [
		^ args size = 1 and: [
			  args first isBlock and: [ args first arguments isEmpty ] ] ].
	sel == #ifNotNil: ifTrue: [
		^ args size = 1 and: [
			  args first isBlock and: [ args first arguments size <= 1 ] ] ].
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

{ #category : 'private - analysis' }
LLVMCallCCPlugin >> isAllowedInlinedLoopMessage: aNode [
	"Answer true iff aNode is an eligible structured loop message (`whileTrue:`, `whileFalse:`, `whileTrue`, `whileFalse`, `timesRepeat:`, `to:do:`, `to:by:do:`)."

	| sel args |
	aNode isMessage ifFalse: [ ^ false ].
	aNode isCascaded ifTrue: [ ^ false ].
	sel := aNode selector.
	args := aNode arguments.
	(#( #whileTrue #whileFalse ) includes: sel) ifTrue: [
		^ aNode receiver isBlock and: [
			  aNode receiver arguments isEmpty and: [ args isEmpty ] ] ].
	(#( #whileTrue: #whileFalse: ) includes: sel) ifTrue: [
		^ aNode receiver isBlock and: [
			  aNode receiver arguments isEmpty and: [
				  args size = 1 and: [
					  args first isBlock and: [ args first arguments isEmpty ] ] ] ] ].
	sel == #timesRepeat: ifTrue: [
		^ aNode receiver isBlock not and: [
			  args size = 1 and: [
				  args first isBlock and: [ args first arguments isEmpty ] ] ] ].
	sel == #to:do: ifTrue: [
		^ aNode receiver isBlock not and: [
			  args size = 2 and: [
				  args second isBlock and: [ args second arguments size = 1 ] ] ] ].
	sel == #to:by:do: ifTrue: [
		^ aNode receiver isBlock not and: [
			  args size = 3 and: [
				  args third isBlock and: [ args third arguments size = 1 ] ] ] ].
	^ false
]

{ #category : 'private - analysis' }
LLVMCallCCPlugin >> isDirectKExitMessage: aNode kName: kName shadowed: shadowedSet [

	| sel |
	(shadowedSet includes: kName) ifTrue: [ ^ false ].
	aNode isMessage ifFalse: [ ^ false ].
	aNode isCascaded ifTrue: [ ^ false ].
	(aNode receiver isVariable and: [ aNode receiver name asSymbol == kName ])
		ifFalse: [ ^ false ].
	sel := aNode selector.
	((sel == #value: or: [ sel == #cull: ]) and: [ aNode arguments size = 1 ])
		ifTrue: [ ^ true ].
	(sel == #value and: [ aNode arguments isEmpty ]) ifTrue: [ ^ true ].
	^ false
]

{ #category : 'private - analysis' }
LLVMCallCCPlugin >> isEligibleCallCCMessage: aMessageNode [

	| body kName |
	(self hasCallCCMessageShape: aMessageNode) ifFalse: [ ^ false ].
	body := aMessageNode receiver body.
	(self containsThisContextIn: body) ifTrue: [ ^ false ].
	kName := aMessageNode receiver arguments first name asSymbol.
	^ self
		  isSoundInSequence: body
		  kName: kName
		  shadowed: Set new
		  inAllowedContext: true
]

{ #category : 'private - analysis' }
LLVMCallCCPlugin >> isSoundInInlinedBlock: aBlockNode kName: kName shadowed: shadowedSet inAllowedContext: allowedBool [

	| innerShadowed |
	innerShadowed := shadowedSet copy.
	aBlockNode argumentNames do: [ :an | innerShadowed add: an asSymbol ].
	(innerShadowed includes: kName) ifTrue: [ ^ true ].
	^ self
		  isSoundInSequence: aBlockNode body
		  kName: kName
		  shadowed: innerShadowed
		  inAllowedContext: allowedBool
]

{ #category : 'private - analysis' }
LLVMCallCCPlugin >> isSoundInNode: aNode kName: kName shadowed: shadowedSet inAllowedContext: allowedBool [

	(shadowedSet includes: kName) ifTrue: [ ^ true ].
	aNode isVariable ifTrue: [ ^ aNode name asSymbol ~~ kName ].
	aNode isSequence ifTrue: [
		^ self
			  isSoundInSequence: aNode
			  kName: kName
			  shadowed: shadowedSet
			  inAllowedContext: allowedBool ].
	aNode isBlock ifTrue: [
		^ self
			  isSoundInInlinedBlock: aNode
			  kName: kName
			  shadowed: shadowedSet
			  inAllowedContext: false ].
	aNode isMessage ifTrue: [
		(allowedBool and: [
			 self isDirectKExitMessage: aNode kName: kName shadowed: shadowedSet ])
			ifTrue: [
				^ aNode arguments allSatisfy: [ :arg |
					  self
						  isSoundInNode: arg
						  kName: kName
						  shadowed: shadowedSet
						  inAllowedContext: allowedBool ] ].
		(allowedBool and: [ self isAllowedInlinedConditionalMessage: aNode ])
			ifTrue: [
				(self
					 isSoundInNode: aNode receiver
					 kName: kName
					 shadowed: shadowedSet
					 inAllowedContext: true) ifFalse: [ ^ false ].
				^ aNode arguments allSatisfy: [ :blk |
					  self
						  isSoundInInlinedBlock: blk
						  kName: kName
						  shadowed: shadowedSet
						  inAllowedContext: true ] ].
		(allowedBool and: [ self isAllowedInlinedLoopMessage: aNode ])
			ifTrue: [
				| sel |
				sel := aNode selector.
				(#( #whileTrue #whileFalse #whileTrue: #whileFalse: ) includes: sel)
					ifTrue: [
						(self
							 isSoundInInlinedBlock: aNode receiver
							 kName: kName
							 shadowed: shadowedSet
							 inAllowedContext: true) ifFalse: [ ^ false ].
						^ aNode arguments allSatisfy: [ :blk |
							  self
								  isSoundInInlinedBlock: blk
								  kName: kName
								  shadowed: shadowedSet
								  inAllowedContext: true ] ].
				sel == #timesRepeat: ifTrue: [
					^ (self
						   isSoundInNode: aNode receiver
						   kName: kName
						   shadowed: shadowedSet
						   inAllowedContext: true) and: [
						  self
							  isSoundInInlinedBlock: aNode arguments first
							  kName: kName
							  shadowed: shadowedSet
							  inAllowedContext: true ] ].
				sel == #to:do: ifTrue: [
					^ (self
						   isSoundInNode: aNode receiver
						   kName: kName
						   shadowed: shadowedSet
						   inAllowedContext: true) and: [
						  (self
							   isSoundInNode: aNode arguments first
							   kName: kName
							   shadowed: shadowedSet
							   inAllowedContext: true) and: [
							  self
								  isSoundInInlinedBlock: aNode arguments second
								  kName: kName
								  shadowed: shadowedSet
								  inAllowedContext: true ] ] ].
				sel == #to:by:do: ifTrue: [
					^ (self
						   isSoundInNode: aNode receiver
						   kName: kName
						   shadowed: shadowedSet
						   inAllowedContext: true) and: [
						  (self
							   isSoundInNode: aNode arguments first
							   kName: kName
							   shadowed: shadowedSet
							   inAllowedContext: true) and: [
							  (self
								   isSoundInNode: aNode arguments second
								   kName: kName
								   shadowed: shadowedSet
								   inAllowedContext: true) and: [
								  self
									  isSoundInInlinedBlock: aNode arguments third
									  kName: kName
									  shadowed: shadowedSet
									  inAllowedContext: true ] ] ] ] ].
		(self
			 isSoundInNode: aNode receiver
			 kName: kName
			 shadowed: shadowedSet
			 inAllowedContext: allowedBool) ifFalse: [ ^ false ].
		^ aNode arguments allSatisfy: [ :arg |
			  self
				  isSoundInNode: arg
				  kName: kName
				  shadowed: shadowedSet
				  inAllowedContext: allowedBool ] ].
	aNode isCascade ifTrue: [
		(self
			 isSoundInNode: aNode receiver
			 kName: kName
			 shadowed: shadowedSet
			 inAllowedContext: allowedBool) ifFalse: [ ^ false ].
		^ aNode messages allSatisfy: [ :m |
			  m arguments allSatisfy: [ :arg |
				  self
					  isSoundInNode: arg
					  kName: kName
					  shadowed: shadowedSet
					  inAllowedContext: allowedBool ] ] ].
	aNode isAssignment ifTrue: [
		^ (self
			   isSoundInNode: aNode variable
			   kName: kName
			   shadowed: shadowedSet
			   inAllowedContext: allowedBool) and: [
			  self
				  isSoundInNode: aNode value
				  kName: kName
				  shadowed: shadowedSet
				  inAllowedContext: allowedBool ] ].
	aNode isReturn ifTrue: [
		^ self
			  isSoundInNode: aNode value
			  kName: kName
			  shadowed: shadowedSet
			  inAllowedContext: allowedBool ].
	aNode isDynamicArray ifTrue: [
		^ aNode statements allSatisfy: [ :s |
			  self
				  isSoundInNode: s
				  kName: kName
				  shadowed: shadowedSet
				  inAllowedContext: allowedBool ] ].
	^ aNode children allSatisfy: [ :child |
		  self
			  isSoundInNode: child
			  kName: kName
			  shadowed: shadowedSet
			  inAllowedContext: allowedBool ]
]

{ #category : 'private - analysis' }
LLVMCallCCPlugin >> isSoundInSequence: aSequenceNode kName: kName shadowed: shadowedSet inAllowedContext: allowedBool [

	| innerShadowed |
	innerShadowed := shadowedSet copy.
	aSequenceNode temporaryNames do: [ :tn | innerShadowed add: tn asSymbol ].
	(innerShadowed includes: kName) ifTrue: [ ^ true ].
	^ aSequenceNode statements allSatisfy: [ :stmt |
		  self
			  isSoundInNode: stmt
			  kName: kName
			  shadowed: innerShadowed
			  inAllowedContext: allowedBool ]
]

{ #category : 'private - lowering' }
LLVMCallCCPlugin >> lowerCallCCMessage: aMessageNode [

	| block body kName interval savedK savedDone savedRes savedTemps loweredSeq allTemps stmts wrapper |
	block := aMessageNode receiver.
	body := block body.
	kName := block arguments first name asSymbol.
	interval := aMessageNode sourceInterval.
	transformedCount := transformedCount + 1.

	"Case 1: continuation parameter k is never referenced in body"
	(self containsReferencesTo: kName in: body shadowed: Set new) ifFalse: [
		^ self lowerUnusedCallCCBody: body interval: interval ].

	"Case 2: structured local early-exit lowering via __cc_done / __cc_res"
	savedK := activeKName.
	savedDone := activeDoneVar.
	savedRes := activeResVar.
	savedTemps := activeTemps.
	^ [
		activeKName := kName.
		activeDoneVar := self freshTempName: '__cc_done'.
		activeResVar := self freshTempName: '__cc_res'.
		activeTemps := OrderedCollection with: activeDoneVar with: activeResVar.

		loweredSeq := self
			              lowerSequenceNode: body
			              intoResultVar: activeResVar
			              boundArgNames: #(  )
			              boundArgValueNodes: #(  )
			              shadowed: Set new
			              renameMap: Dictionary new.

		allTemps := (activeTemps collect: [ :tn | self varNode: tn ]) asOrderedCollection.
		allTemps addAll: loweredSeq temporaries.

		stmts := OrderedCollection
			         with: (self assign: activeDoneVar value: (self literalNode: false))
			         with: (self assign: activeResVar value: (self literalNode: nil)).
		stmts addAll: loweredSeq statements.
		stmts add: (self varNode: activeResVar).

		wrapper := self
			           message: (self literalNode: true)
			           selector: #ifTrue:
			           arguments: {
					           self blockNode:
						           (self sequenceNodeTemporaries: allTemps statements: stmts) }.
		self stampMissingSourcePositions: interval on: wrapper ]
		  ensure: [
			  activeKName := savedK.
			  activeDoneVar := savedDone.
			  activeResVar := savedRes.
			  activeTemps := savedTemps ]
]

{ #category : 'private - lowering' }
LLVMCallCCPlugin >> lowerConditionalDispatchOn: condValNode message: msgNode intoResultVar: targetVarOrNil shadowed: shadowedSet renameMap: renameMap [

	| sel args |
	sel := msgNode selector.
	args := msgNode arguments.

	sel == #ifTrue: ifTrue: [
		| thenBlk |
		thenBlk := self
			           lowerInlinedBlock: args first
			           intoResultVar: targetVarOrNil
			           boundArgValueNode: nil
			           shadowed: shadowedSet
			           renameMap: renameMap.
		^ targetVarOrNil
			  ifNil: [
				  { self message: condValNode selector: #ifTrue: arguments: { thenBlk } } ]
			  ifNotNil: [
				  { self
					    message: condValNode
					    selector: #ifTrue:ifFalse:
					    arguments: {
							    thenBlk.
							    self blockNode: (self sequenceNode: {
									     self assign: targetVarOrNil value: (self literalNode: nil) }) } } ] ].

	sel == #ifFalse: ifTrue: [
		| elseBlk |
		elseBlk := self
			           lowerInlinedBlock: args first
			           intoResultVar: targetVarOrNil
			           boundArgValueNode: nil
			           shadowed: shadowedSet
			           renameMap: renameMap.
		^ targetVarOrNil
			  ifNil: [
				  { self message: condValNode selector: #ifFalse: arguments: { elseBlk } } ]
			  ifNotNil: [
				  { self
					    message: condValNode
					    selector: #ifFalse:ifTrue:
					    arguments: {
							    elseBlk.
							    self blockNode: (self sequenceNode: {
									     self assign: targetVarOrNil value: (self literalNode: nil) }) } } ] ].

	(sel == #ifTrue:ifFalse: or: [ sel == #ifFalse:ifTrue: ]) ifTrue: [
		| blk1 blk2 |
		blk1 := self
			        lowerInlinedBlock: args first
			        intoResultVar: targetVarOrNil
			        boundArgValueNode: nil
			        shadowed: shadowedSet
			        renameMap: renameMap.
		blk2 := self
			        lowerInlinedBlock: args second
			        intoResultVar: targetVarOrNil
			        boundArgValueNode: nil
			        shadowed: shadowedSet
			        renameMap: renameMap.
		^ { self message: condValNode selector: sel arguments: { blk1. blk2 } } ].

	sel == #and: ifTrue: [
		| rhsBlk |
		rhsBlk := self
			          lowerInlinedBlock: args first
			          intoResultVar: targetVarOrNil
			          boundArgValueNode: nil
			          shadowed: shadowedSet
			          renameMap: renameMap.
		^ targetVarOrNil
			  ifNil: [
				  { self message: condValNode selector: #ifTrue: arguments: { rhsBlk } } ]
			  ifNotNil: [
				  { self
					    message: condValNode
					    selector: #ifTrue:ifFalse:
					    arguments: {
							    rhsBlk.
							    self blockNode: (self sequenceNode: {
									     self assign: targetVarOrNil value: (self literalNode: false) }) } } ] ].

	sel == #or: ifTrue: [
		| rhsBlk |
		rhsBlk := self
			          lowerInlinedBlock: args first
			          intoResultVar: targetVarOrNil
			          boundArgValueNode: nil
			          shadowed: shadowedSet
			          renameMap: renameMap.
		^ targetVarOrNil
			  ifNil: [
				  { self message: condValNode selector: #ifFalse: arguments: { rhsBlk } } ]
			  ifNotNil: [
				  { self
					    message: condValNode
					    selector: #ifTrue:ifFalse:
					    arguments: {
							    self blockNode: (self sequenceNode: {
									     self assign: targetVarOrNil value: (self literalNode: true) }).
							    rhsBlk } } ] ].

	sel == #ifNil: ifTrue: [
		| recvVar nilBlk |
		recvVar := self freshTempName: '__cc_recv'.
		activeTemps add: recvVar.
		nilBlk := self
			          lowerInlinedBlock: args first
			          intoResultVar: targetVarOrNil
			          boundArgValueNode: nil
			          shadowed: shadowedSet
			          renameMap: renameMap.
		^ targetVarOrNil
			  ifNil: [
				  {
					  self assign: recvVar value: condValNode.
					  self message: (self varNode: recvVar) selector: #ifNil: arguments: { nilBlk } } ]
			  ifNotNil: [
				  {
					  self assign: recvVar value: condValNode.
					  self
						  message: (self varNode: recvVar)
						  selector: #ifNil:ifNotNil:
						  arguments: {
								  nilBlk.
								  self blockNode: (self sequenceNode: {
										   self assign: targetVarOrNil value: (self varNode: recvVar) }) } } ] ].

	sel == #ifNotNil: ifTrue: [
		| recvVar notNilBlk |
		recvVar := self freshTempName: '__cc_recv'.
		activeTemps add: recvVar.
		notNilBlk := self
			             lowerInlinedBlock: args first
			             intoResultVar: targetVarOrNil
			             boundArgValueNode: (self varNode: recvVar)
			             shadowed: shadowedSet
			             renameMap: renameMap.
		^ targetVarOrNil
			  ifNil: [
				  {
					  self assign: recvVar value: condValNode.
					  self message: (self varNode: recvVar) selector: #ifNotNil: arguments: { notNilBlk } } ]
			  ifNotNil: [
				  {
					  self assign: recvVar value: condValNode.
					  self
						  message: (self varNode: recvVar)
						  selector: #ifNil:ifNotNil:
						  arguments: {
								  self blockNode: (self sequenceNode: {
										   self assign: targetVarOrNil value: (self literalNode: nil) }).
								  notNilBlk } } ] ].

	(sel == #ifNil:ifNotNil: or: [ sel == #ifNotNil:ifNil: ]) ifTrue: [
		| recvVar nilRaw notNilRaw nilBlk notNilBlk |
		recvVar := self freshTempName: '__cc_recv'.
		activeTemps add: recvVar.
		nilRaw := sel == #ifNil:ifNotNil:
			          ifTrue: [ args first ]
			          ifFalse: [ args second ].
		notNilRaw := sel == #ifNil:ifNotNil:
			             ifTrue: [ args second ]
			             ifFalse: [ args first ].
		nilBlk := self
			          lowerInlinedBlock: nilRaw
			          intoResultVar: targetVarOrNil
			          boundArgValueNode: nil
			          shadowed: shadowedSet
			          renameMap: renameMap.
		notNilBlk := self
			             lowerInlinedBlock: notNilRaw
			             intoResultVar: targetVarOrNil
			             boundArgValueNode: (self varNode: recvVar)
			             shadowed: shadowedSet
			             renameMap: renameMap.
		^ {
			  self assign: recvVar value: condValNode.
			  self
				  message: (self varNode: recvVar)
				  selector: #ifNil:ifNotNil:
				  arguments: { nilBlk. notNilBlk } } ].

	self error: 'Unexpected conditional selector: ' , sel asString
]

{ #category : 'private - lowering' }
LLVMCallCCPlugin >> lowerConditionalMessage: msgNode intoResultVar: targetVarOrNil shadowed: shadowedSet renameMap: renameMap [

	(self containsReferencesTo: activeKName in: msgNode receiver shadowed: shadowedSet)
		ifTrue: [
			^ self
				  lowerExpressionsLeftToRight: { msgNode receiver }
				  shadowed: shadowedSet
				  renameMap: renameMap
				  thenBuild: [ :vals |
					  self
						  lowerConditionalDispatchOn: vals first
						  message: msgNode
						  intoResultVar: targetVarOrNil
						  shadowed: shadowedSet
						  renameMap: renameMap ] ].
	^ (self
		   lowerConditionalDispatchOn: (self prepareKFreeNode: msgNode receiver copy using: renameMap)
		   message: msgNode
		   intoResultVar: targetVarOrNil
		   shadowed: shadowedSet
		   renameMap: renameMap) asOrderedCollection
]

{ #category : 'private - lowering' }
LLVMCallCCPlugin >> lowerExpressions: exprList at: idx collected: valNodes shadowed: shadowedSet renameMap: renameMap thenBuild: buildBlock [

	| expr hasKHere hasKLater |
	idx > exprList size ifTrue: [
		^ (buildBlock value: valNodes) asOrderedCollection ].
	expr := exprList at: idx.
	hasKHere := self containsReferencesTo: activeKName in: expr shadowed: shadowedSet.
	hasKLater := (idx + 1 to: exprList size) anySatisfy: [ :j |
		             self
			             containsReferencesTo: activeKName
			             in: (exprList at: j)
			             shadowed: shadowedSet ].

	hasKHere ifFalse: [
		| cleanExpr tmp out |
		cleanExpr := self prepareKFreeNode: expr copy using: renameMap.
		(hasKLater not or: [ cleanExpr isLiteralNode ]) ifTrue: [
			^ self
				  lowerExpressions: exprList
				  at: idx + 1
				  collected: (valNodes copyWith: cleanExpr)
				  shadowed: shadowedSet
				  renameMap: renameMap
				  thenBuild: buildBlock ].
		tmp := self freshTempName: '__cc_v'.
		activeTemps add: tmp.
		out := OrderedCollection with: (self assign: tmp value: cleanExpr).
		out addAll: (self
				 lowerExpressions: exprList
				 at: idx + 1
				 collected: (valNodes copyWith: (self varNode: tmp))
				 shadowed: shadowedSet
				 renameMap: renameMap
				 thenBuild: buildBlock).
		^ out ].

	"hasKHere is true: evaluate expr into tmp, then guard remaining operands & buildBlock with activeDoneVar ifFalse:"
	^ self
		  lowerKExpression: expr
		  andContinueWith: [ :valNode |
			  self
				  lowerExpressions: exprList
				  at: idx + 1
				  collected: (valNodes copyWith: valNode)
				  shadowed: shadowedSet
				  renameMap: renameMap
				  thenBuild: buildBlock ]
		  shadowed: shadowedSet
		  renameMap: renameMap
]

{ #category : 'private - lowering' }
LLVMCallCCPlugin >> lowerExpressionsLeftToRight: exprList shadowed: shadowedSet renameMap: renameMap thenBuild: buildBlock [

	^ self
		  lowerExpressions: exprList
		  at: 1
		  collected: #(  )
		  shadowed: shadowedSet
		  renameMap: renameMap
		  thenBuild: buildBlock
]

{ #category : 'private - lowering' }
LLVMCallCCPlugin >> lowerInlinedBlock: aBlockNode intoResultVar: targetVarOrNil boundArgValueNode: argValOrNil shadowed: shadowedSet renameMap: renameMap [

	| argNames valNodes seq |
	argNames := aBlockNode argumentNames.
	valNodes := (argNames isNotEmpty and: [ argValOrNil notNil ])
		            ifTrue: [ { argValOrNil } ]
		            ifFalse: [ #(  ) ].
	seq := self
		       lowerSequenceNode: aBlockNode body
		       intoResultVar: targetVarOrNil
		       boundArgNames: (valNodes isEmpty ifTrue: [ #(  ) ] ifFalse: [ { argNames first } ])
		       boundArgValueNodes: valNodes
		       shadowed: shadowedSet
		       renameMap: renameMap.
	^ self blockNode: seq
]

{ #category : 'private - lowering' }
LLVMCallCCPlugin >> lowerKExpression: expr andContinueWith: continuationBlock shadowed: shadowedSet renameMap: renameMap [

	| tmp out rest |
	tmp := self freshTempName: '__cc_v'.
	activeTemps add: tmp.
	out := self
		       lowerKStatement: expr
		       intoResultVar: tmp
		       shadowed: shadowedSet
		       renameMap: renameMap.
	rest := continuationBlock value: (self varNode: tmp).
	rest isEmpty ifFalse: [
		out add: (self
				 message: (self varNode: activeDoneVar)
				 selector: #ifFalse:
				 arguments: { self blockNode: (self sequenceNode: rest) }) ].
	^ out
]

{ #category : 'private - lowering' }
LLVMCallCCPlugin >> lowerKStatement: stmt intoResultVar: targetVarOrNil shadowed: shadowedSet renameMap: renameMap [

	stmt isReturn ifTrue: [
		^ self
			  lowerExpressionsLeftToRight: { stmt value }
			  shadowed: shadowedSet
			  renameMap: renameMap
			  thenBuild: [ :vals | { self returnNode: vals first } ] ].

	stmt isAssignment ifTrue: [
		| lhsName |
		lhsName := renameMap
			           at: stmt variable name asSymbol
			           ifAbsent: [ stmt variable name ].
		^ self
			  lowerExpressionsLeftToRight: { stmt value }
			  shadowed: shadowedSet
			  renameMap: renameMap
			  thenBuild: [ :vals |
				  | assignStmt |
				  assignStmt := self assign: lhsName value: vals first.
				  (targetVarOrNil isNil or: [ targetVarOrNil = lhsName ])
					  ifTrue: [ { assignStmt } ]
					  ifFalse: [
						  {
							  assignStmt.
							  self assign: targetVarOrNil value: (self varNode: lhsName) } ] ] ].

	(self isDirectKExitMessage: stmt kName: activeKName shadowed: shadowedSet)
		ifTrue: [
			| rawArg |
			rawArg := stmt arguments isEmpty
				          ifTrue: [ self literalNode: nil ]
				          ifFalse: [ stmt arguments first ].
			(self containsReferencesTo: activeKName in: rawArg shadowed: shadowedSet)
				ifFalse: [
					| cleanArg |
					cleanArg := self prepareKFreeNode: rawArg copy using: renameMap.
					^ OrderedCollection
						  with: (self assign: activeResVar value: cleanArg)
						  with: (self assign: activeDoneVar value: (self literalNode: true)) ]
				ifTrue: [
					^ self
						  lowerExpressionsLeftToRight: { rawArg }
						  shadowed: shadowedSet
						  renameMap: renameMap
						  thenBuild: [ :vals |
							  {
								  self assign: activeResVar value: vals first.
								  self assign: activeDoneVar value: (self literalNode: true) } ] ] ].

	(self isAllowedInlinedConditionalMessage: stmt) ifTrue: [
		^ self
			  lowerConditionalMessage: stmt
			  intoResultVar: targetVarOrNil
			  shadowed: shadowedSet
			  renameMap: renameMap ].

	(self isAllowedInlinedLoopMessage: stmt) ifTrue: [
		^ self
			  lowerLoopMessage: stmt
			  intoResultVar: targetVarOrNil
			  shadowed: shadowedSet
			  renameMap: renameMap ].

	stmt isDynamicArray ifTrue: [
		^ self
			  lowerExpressionsLeftToRight: stmt statements asArray
			  shadowed: shadowedSet
			  renameMap: renameMap
			  thenBuild: [ :vals |
				  | arr |
				  arr := self dynamicArrayNode: vals.
				  targetVarOrNil
					  ifNil: [ { arr } ]
					  ifNotNil: [ { self assign: targetVarOrNil value: arr } ] ] ].

	stmt isCascade ifTrue: [
		^ self
			  lowerExpressionsLeftToRight: { stmt receiver }
			  shadowed: shadowedSet
			  renameMap: renameMap
			  thenBuild: [ :rVals |
				  | casVar syntheticMsgs out |
				  casVar := self freshTempName: '__cc_cas'.
				  activeTemps add: casVar.
				  syntheticMsgs := stmt messages collect: [ :m |
					                   self
						                   message: (self varNode: casVar)
						                   selector: m selector
						                   arguments: (m arguments collect: #copy) ].
				  out := OrderedCollection with: (self assign: casVar value: rVals first).
				  out addAll: (self
						   lowerStatements: syntheticMsgs
						   from: 1
						   intoResultVar: targetVarOrNil
						   shadowed: shadowedSet
						   renameMap: renameMap).
				  out ] ].

	stmt isMessage ifTrue: [
		^ self
			  lowerExpressionsLeftToRight: ({ stmt receiver } , stmt arguments asArray)
			  shadowed: shadowedSet
			  renameMap: renameMap
			  thenBuild: [ :vals |
				  | msg |
				  msg := self
					         message: vals first
					         selector: stmt selector
					         arguments: vals allButFirst.
				  targetVarOrNil
					  ifNil: [ { msg } ]
					  ifNotNil: [ { self assign: targetVarOrNil value: msg } ] ] ].

	self error: 'Unexpected AST node in lowerKStatement: ' , stmt class name
]

{ #category : 'private - lowering' }
LLVMCallCCPlugin >> lowerLoopMessage: msgNode intoResultVar: targetVarOrNil shadowed: shadowedSet renameMap: renameMap [

	| sel |
	sel := msgNode selector.
	(#( #whileTrue #whileFalse #whileTrue: #whileFalse: ) includes: sel)
		ifTrue: [
			^ self
				  lowerWhileLoopMessage: msgNode
				  intoResultVar: targetVarOrNil
				  shadowed: shadowedSet
				  renameMap: renameMap ].
	sel == #timesRepeat: ifTrue: [
		^ self
			  lowerTimesRepeatMessage: msgNode
			  intoResultVar: targetVarOrNil
			  shadowed: shadowedSet
			  renameMap: renameMap ].
	(sel == #to:do: or: [ sel == #to:by:do: ]) ifTrue: [
		^ self
			  lowerToDoLoopMessage: msgNode
			  intoResultVar: targetVarOrNil
			  shadowed: shadowedSet
			  renameMap: renameMap ].
	self error: 'Unexpected loop selector: ' , sel asString
]

{ #category : 'private - lowering' }
LLVMCallCCPlugin >> lowerSequenceNode: aSequenceNode intoResultVar: targetVarOrNil boundArgNames: argNames boundArgValueNodes: argValNodes shadowed: shadowedSet renameMap: renameMap [

	| innerShadowed innerRenames localTempVars prefixStmts seqStmts |
	innerShadowed := shadowedSet copy.
	innerRenames := renameMap copy.
	localTempVars := OrderedCollection new.
	prefixStmts := OrderedCollection new.

	argNames withIndexDo: [ :an :idx |
		| sym fresh |
		sym := an asSymbol.
		fresh := self freshTempName: '__cc_a_' , an.
		localTempVars add: (self varNode: fresh).
		innerRenames at: sym put: fresh.
		innerShadowed add: sym.
		prefixStmts add: (self assign: fresh value: (argValNodes at: idx)) ].

	aSequenceNode temporaryNames do: [ :tn |
		| sym fresh |
		sym := tn asSymbol.
		fresh := self freshTempName: '__cc_t_' , tn.
		localTempVars add: (self varNode: fresh).
		innerRenames at: sym put: fresh.
		innerShadowed add: sym.
		prefixStmts add: (self assign: fresh value: (self literalNode: nil)) ].

	seqStmts := aSequenceNode statements.
	seqStmts isEmpty
		ifTrue: [
			targetVarOrNil ifNotNil: [
				prefixStmts add: (self assign: targetVarOrNil value: (self literalNode: nil)) ] ]
		ifFalse: [
			prefixStmts addAll: (self
					 lowerStatements: seqStmts
					 from: 1
					 intoResultVar: targetVarOrNil
					 shadowed: innerShadowed
					 renameMap: innerRenames) ].

	^ self
		  sequenceNodeTemporaries: localTempVars
		  statements: prefixStmts
]

{ #category : 'private - lowering' }
LLVMCallCCPlugin >> lowerStatements: stmts from: startIndex intoResultVar: targetVarOrNil shadowed: shadowedSet renameMap: renameMap [

	| result idx |
	result := OrderedCollection new.
	idx := startIndex.
	[ idx <= stmts size ] whileTrue: [
		| stmt isLast stmtTarget |
		stmt := stmts at: idx.
		isLast := idx = stmts size.
		stmtTarget := isLast
			              ifTrue: [ targetVarOrNil ]
			              ifFalse: [ nil ].

		(self containsReferencesTo: activeKName in: stmt shadowed: shadowedSet)
			ifFalse: [
				| cleanStmt |
				cleanStmt := self prepareKFreeNode: stmt copy using: renameMap.
				cleanStmt isReturn
					ifTrue: [
						result add: cleanStmt.
						^ result ]
					ifFalse: [
						stmtTarget
							ifNil: [ result add: cleanStmt ]
							ifNotNil: [ result add: (self assign: stmtTarget value: cleanStmt) ] ] ]
			ifTrue: [
				result addAll: (self
						 lowerKStatement: stmt
						 intoResultVar: stmtTarget
						 shadowed: shadowedSet
						 renameMap: renameMap).
				isLast ifFalse: [
					| rest |
					rest := self
						        lowerStatements: stmts
						        from: idx + 1
						        intoResultVar: targetVarOrNil
						        shadowed: shadowedSet
						        renameMap: renameMap.
					result add: (self
							 message: (self varNode: activeDoneVar)
							 selector: #ifFalse:
							 arguments: { self blockNode: (self sequenceNode: rest) }).
					^ result ] ].
		idx := idx + 1 ].
	^ result
]

{ #category : 'private - lowering' }
LLVMCallCCPlugin >> lowerTimesRepeatMessage: msgNode intoResultVar: targetVarOrNil shadowed: shadowedSet renameMap: renameMap [

	^ self
		  lowerExpressionsLeftToRight: { msgNode receiver }
		  shadowed: shadowedSet
		  renameMap: renameMap
		  thenBuild: [ :vals |
			  | cntVar iterVar bodyBlk bodyStmts condBlk out |
			  cntVar := self freshTempName: '__cc_cnt'.
			  iterVar := self freshTempName: '__cc_iter'.
			  activeTemps
				  add: cntVar;
				  add: iterVar.
			  bodyBlk := self
				             lowerInlinedBlock: msgNode arguments first
				             intoResultVar: nil
				             boundArgValueNode: nil
				             shadowed: shadowedSet
				             renameMap: renameMap.
			  bodyStmts := bodyBlk body statements asOrderedCollection.
			  bodyStmts add: (self
					   message: (self varNode: activeDoneVar)
					   selector: #ifFalse:
					   arguments: {
							   self blockNode: (self sequenceNode: {
									    self
										    assign: iterVar
										    value: (self
												     message: (self varNode: iterVar)
												     selector: #+
												     arguments: { self literalNode: 1 }) }) }).
			  bodyBlk body statements: bodyStmts.
			  condBlk := self blockNode: (self sequenceNode: {
						              self guardNotDoneAndThen: (self
								               message: (self varNode: iterVar)
								               selector: #<=
								               arguments: { self varNode: cntVar }) }).
			  out := OrderedCollection
				         with: (self assign: cntVar value: vals first)
				         with: (self assign: iterVar value: (self literalNode: 1))
				         with: (self message: condBlk selector: #whileTrue: arguments: { bodyBlk }).
			  targetVarOrNil ifNotNil: [
				  out add: (self
						   message: (self varNode: activeDoneVar)
						   selector: #ifFalse:
						   arguments: {
								   self blockNode: (self sequenceNode: {
										    self assign: targetVarOrNil value: (self varNode: cntVar) }) }) ].
			  out ]
]

{ #category : 'private - lowering' }
LLVMCallCCPlugin >> lowerToDoLoopMessage: msgNode intoResultVar: targetVarOrNil shadowed: shadowedSet renameMap: renameMap [

	| hasBy stepInput doBlk headerInputs |
	hasBy := msgNode selector == #to:by:do:.
	stepInput := hasBy
		             ifTrue: [ msgNode arguments second ]
		             ifFalse: [ self literalNode: 1 ].
	doBlk := hasBy
		         ifTrue: [ msgNode arguments third ]
		         ifFalse: [ msgNode arguments second ].
	headerInputs := hasBy
		                ifTrue: [ { msgNode receiver. msgNode arguments first. stepInput } ]
		                ifFalse: [ { msgNode receiver. msgNode arguments first } ].

	^ self
		  lowerExpressionsLeftToRight: headerInputs
		  shadowed: shadowedSet
		  renameMap: renameMap
		  thenBuild: [ :vals |
			  | startVar stopVar idxVar stepVar out boundCheck incNode bodyBlk bodyStmts condBlk |
			  startVar := self freshTempName: '__cc_start'.
			  stopVar := self freshTempName: '__cc_stop'.
			  idxVar := self freshTempName: '__cc_idx'.
			  activeTemps
				  add: startVar;
				  add: stopVar;
				  add: idxVar.
			  out := OrderedCollection
				         with: (self assign: startVar value: vals first)
				         with: (self assign: stopVar value: vals second)
				         with: (self assign: idxVar value: (self varNode: startVar)).

			  hasBy
				  ifFalse: [
					  boundCheck := self
						                message: (self varNode: idxVar)
						                selector: #<=
						                arguments: { self varNode: stopVar }.
					  incNode := self literalNode: 1 ]
				  ifTrue: [
					  stepVar := self freshTempName: '__cc_step'.
					  activeTemps add: stepVar.
					  out add: (self assign: stepVar value: vals third).
					  incNode := self varNode: stepVar.
					  (stepInput isLiteralNode and: [
						   stepInput value isNumber and: [ stepInput value ~= 0 ] ])
						  ifTrue: [
							  boundCheck := self
								                message: (self varNode: idxVar)
								                selector: (stepInput value > 0
										                 ifTrue: [ #<= ]
										                 ifFalse: [ #>= ])
								                arguments: { self varNode: stopVar } ]
						  ifFalse: [
							  out add: (self
									   message: (self
											    message: (self varNode: stepVar)
											    selector: #=
											    arguments: { self literalNode: 0 })
									   selector: #ifTrue:
									   arguments: {
											   self blockNode: (self sequenceNode: {
													    self
														    message: (self varNode: #DomainError)
														    selector: #signal:
														    arguments: { self literalNode: 'step must be non-zero' } }) }).
							  boundCheck := self
								                message: (self
										                 message: (self varNode: stepVar)
										                 selector: #<
										                 arguments: { self literalNode: 0 })
								                selector: #ifTrue:ifFalse:
								                arguments: {
										                self blockNode: (self sequenceNode: {
												                 self
													                 message: (self varNode: idxVar)
													                 selector: #>=
													                 arguments: { self varNode: stopVar } }).
										                self blockNode: (self sequenceNode: {
												                 self
													                 message: (self varNode: idxVar)
													                 selector: #<=
													                 arguments: { self varNode: stopVar } }) } ] ].

			  bodyBlk := self
				             lowerInlinedBlock: doBlk
				             intoResultVar: nil
				             boundArgValueNode: (self varNode: idxVar)
				             shadowed: shadowedSet
				             renameMap: renameMap.
			  bodyStmts := bodyBlk body statements asOrderedCollection.
			  bodyStmts add: (self
					   message: (self varNode: activeDoneVar)
					   selector: #ifFalse:
					   arguments: {
							   self blockNode: (self sequenceNode: {
									    self
										    assign: idxVar
										    value: (self
												     message: (self varNode: idxVar)
												     selector: #+
												     arguments: { incNode }) }) }).
			  bodyBlk body statements: bodyStmts.

			  condBlk := self blockNode: (self sequenceNode: {
						              self guardNotDoneAndThen: boundCheck }).
			  out add: (self message: condBlk selector: #whileTrue: arguments: { bodyBlk }).
			  targetVarOrNil ifNotNil: [
				  out add: (self
						   message: (self varNode: activeDoneVar)
						   selector: #ifFalse:
						   arguments: {
								   self blockNode: (self sequenceNode: {
										    self assign: targetVarOrNil value: (self varNode: startVar) }) }) ].
			  out ]
]

{ #category : 'private - lowering' }
LLVMCallCCPlugin >> lowerUnusedCallCCBody: aSequenceNode interval: anInterval [

	| renameMap localTemps stmts wrapper |
	aSequenceNode statements isEmpty ifTrue: [
		^ self stampMissingSourcePositions: anInterval on: (self literalNode: nil) ].
	(aSequenceNode temporaries isEmpty and: [
		 aSequenceNode statements size = 1 and: [
			 aSequenceNode statements first isReturn not ] ]) ifTrue: [
		^ self prepareKFreeNode: aSequenceNode statements first copy using: Dictionary new ].

	renameMap := Dictionary new.
	localTemps := OrderedCollection new.
	stmts := OrderedCollection new.
	aSequenceNode temporaryNames do: [ :tn |
		| fresh |
		fresh := self freshTempName: '__cc_t_' , tn.
		localTemps add: (self varNode: fresh).
		renameMap at: tn asSymbol put: fresh.
		stmts add: (self assign: fresh value: (self literalNode: nil)) ].
	aSequenceNode statements do: [ :s |
		stmts add: (self prepareKFreeNode: s copy using: renameMap) ].
	wrapper := self
		           message: (self literalNode: true)
		           selector: #ifTrue:
		           arguments: {
				           self blockNode:
					           (self sequenceNodeTemporaries: localTemps statements: stmts) }.
	^ self stampMissingSourcePositions: anInterval on: wrapper
]

{ #category : 'private - lowering' }
LLVMCallCCPlugin >> lowerWhileLoopMessage: msgNode intoResultVar: targetVarOrNil shadowed: shadowedSet renameMap: renameMap [

	| condRaw wantTrue bodyBlk loopCondBlk out |
	condRaw := msgNode receiver.
	wantTrue := msgNode selector == #whileTrue or: [ msgNode selector == #whileTrue: ].
	bodyBlk := msgNode arguments isEmpty
		           ifTrue: [ self blockNode: (self sequenceNode: #(  )) ]
		           ifFalse: [
			           self
				           lowerInlinedBlock: msgNode arguments first
				           intoResultVar: nil
				           boundArgValueNode: nil
				           shadowed: shadowedSet
				           renameMap: renameMap ].

	((self containsReferencesTo: activeKName in: condRaw shadowed: shadowedSet) not
		 and: [ condRaw body temporaries isEmpty and: [ condRaw body statements size = 1 ] ])
		ifTrue: [
			| cleanCond checkExpr |
			cleanCond := self prepareKFreeNode: condRaw body statements first copy using: renameMap.
			checkExpr := wantTrue
				             ifTrue: [ cleanCond ]
				             ifFalse: [ self negateBooleanExpr: cleanCond ].
			loopCondBlk := self blockNode: (self sequenceNode: {
						                self guardNotDoneAndThen: checkExpr }) ]
		ifFalse: [
			| condResVar loweredCondSeq condStmts checkExpr |
			condResVar := self freshTempName: '__cc_cond'.
			activeTemps add: condResVar.
			loweredCondSeq := self
				                  lowerSequenceNode: condRaw body
				                  intoResultVar: condResVar
				                  boundArgNames: #(  )
				                  boundArgValueNodes: #(  )
				                  shadowed: shadowedSet
				                  renameMap: renameMap.
			checkExpr := wantTrue
				             ifTrue: [ self varNode: condResVar ]
				             ifFalse: [ self negateBooleanExpr: (self varNode: condResVar) ].
			condStmts := loweredCondSeq statements asOrderedCollection.
			condStmts add: (self guardNotDoneAndThen: checkExpr).
			loopCondBlk := self blockNode: (self
					                sequenceNodeTemporaries: loweredCondSeq temporaries
					                statements: {
							                self
								                message: (self varNode: activeDoneVar)
								                selector: #ifTrue:ifFalse:
								                arguments: {
										                self blockNode: (self sequenceNode: { self literalNode: false }).
										                self blockNode: (self sequenceNode: condStmts) } }) ].

	out := OrderedCollection with:
		       (self message: loopCondBlk selector: #whileTrue: arguments: { bodyBlk }).
	targetVarOrNil ifNotNil: [
		out add: (self
				 message: (self varNode: activeDoneVar)
				 selector: #ifFalse:
				 arguments: {
						 self blockNode: (self sequenceNode: {
								  self assign: targetVarOrNil value: (self literalNode: nil) }) }) ].
	^ out
]

{ #category : 'private - lowering' }
LLVMCallCCPlugin >> negateBooleanExpr: anExprNode [

	anExprNode isBlock ifTrue: [
		^ self message: anExprNode selector: #not arguments: #(  ) ].
	^ self
		  message: anExprNode
		  selector: #ifTrue:ifFalse:
		  arguments: {
				  self blockNode: (self sequenceNode: { self literalNode: false }).
				  self blockNode: (self sequenceNode: { self literalNode: true }) }
]

{ #category : 'private - lowering' }
LLVMCallCCPlugin >> prepareKFreeNode: aNode using: renameDict [

	self renameVariablesIn: aNode using: renameDict.
	self ensureInlinedBlockTempsResetIn: aNode.
	^ aNode
]

{ #category : 'private - naming' }
LLVMCallCCPlugin >> renameVariablesIn: aNode using: renameDict [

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

{ #category : 'private - lowering' }
LLVMCallCCPlugin >> stampMissingSourcePositions: anInterval on: aNode [

	| pos |
	(aNode isNil or: [ anInterval isNil or: [ anInterval isEmpty ] ]) ifTrue: [ ^ aNode ].
	pos := anInterval first.
	(aNode isVariable and: [ aNode start isNil ]) ifTrue: [ aNode start: pos ].
	(aNode isReturn and: [ aNode start isNil ]) ifTrue: [ aNode start: pos ].
	(aNode isMessage and: [
		 aNode keywordsPositions isNil or: [ aNode keywordsPositions isEmpty ] ]) ifTrue: [
		aNode keywordsPositions:
			(Array new: (aNode selector numArgs max: 1) withAll: pos) ].
	aNode isCascade
		ifTrue: [
			self stampMissingSourcePositions: anInterval on: aNode receiver.
			aNode messages do: [ :m |
				(m keywordsPositions isNil or: [ m keywordsPositions isEmpty ]) ifTrue: [
					m keywordsPositions:
						(Array new: (m selector numArgs max: 1) withAll: pos) ].
				m arguments do: [ :arg |
					self stampMissingSourcePositions: anInterval on: arg ] ] ]
		ifFalse: [
			aNode children do: [ :c |
				self stampMissingSourcePositions: anInterval on: c ] ].
	^ aNode
]

{ #category : 'transforming' }
LLVMCallCCPlugin >> transform [

	| matching wasAnalyzed outerScope |
	ast isMethod ifFalse: [ ^ self ].
	(#( #DoIt #DoItIn: ) includes: ast selector) ifTrue: [ ^ self ].

	matching := self pragmasNamedAnyOf: self class pragmaSelectors in: ast.
	matching isEmpty ifTrue: [ ^ self ].
	matching size > 1 ifTrue: [
		self
			signalCompileError: 'Duplicate <llvmCallCC> pragma'
			on: matching second.
		^ self ].
	ast isPrimitive ifTrue: [
		self
			signalCompileError: 'Cannot mark primitive method with <llvmCallCC>'
			on: matching first.
		^ self ].

	(self containsCandidateCallCCShapeIn: ast body) ifFalse: [ ^ self ].

	wasAnalyzed := ast scope notNil or: [ self hasAnalyzedSelfVariableIn: ast ].
	outerScope := ast scope ifNotNil: [ :s | s outerScope ].
	self copyAST.
	self collectUsedNamesIn: ast.
	transformedCount := 0.

	ast body: (self transformNodeBottomUp: ast body).

	(transformedCount > 0 and: [ wasAnalyzed ]) ifTrue: [
		ast compilationContext semanticAnalyzerClass new
			compilationContext: ast compilationContext;
			outerScope: outerScope;
			analyze: ast ]
]

{ #category : 'private - lowering' }
LLVMCallCCPlugin >> transformNodeBottomUp: aNode [

	aNode isSequence ifTrue: [
		aNode statements:
			(aNode statements collect: [ :s | self transformNodeBottomUp: s ]) asOrderedCollection.
		^ aNode ].
	aNode isBlock ifTrue: [
		aNode body: (self transformNodeBottomUp: aNode body).
		^ aNode ].
	aNode isMessage ifTrue: [
		aNode receiver: (self transformNodeBottomUp: aNode receiver).
		aNode arguments:
			(aNode arguments collect: [ :arg | self transformNodeBottomUp: arg ]) asOrderedCollection.
		(self isEligibleCallCCMessage: aNode) ifTrue: [
			^ self lowerCallCCMessage: aNode ].
		^ aNode ].
	aNode isCascade ifTrue: [
		| newRecv |
		newRecv := self transformNodeBottomUp: aNode receiver.
		aNode messages do: [ :m |
			m receiver: newRecv.
			m arguments:
				(m arguments collect: [ :arg | self transformNodeBottomUp: arg ]) asOrderedCollection ].
		^ aNode ].
	aNode isAssignment ifTrue: [
		aNode value: (self transformNodeBottomUp: aNode value).
		^ aNode ].
	aNode isReturn ifTrue: [
		aNode value: (self transformNodeBottomUp: aNode value).
		^ aNode ].
	aNode isDynamicArray ifTrue: [
		aNode statements:
			(aNode statements collect: [ :s | self transformNodeBottomUp: s ]) asOrderedCollection.
		^ aNode ].
	^ aNode
]
