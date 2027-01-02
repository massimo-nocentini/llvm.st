"
What the three lowerers of canonical functions (`LLVMPass1HandlerLowerer`, `LLVMPass1WasmHandlerLowerer` and
`LLVMPass2CanonicalLowerer`) must have in common: the walk over the blocks and the phis they insert.
"
Class {
	#name : 'LLVMCanonicalLowerersTest',
	#superclass : 'TestCase',
	#category : 'LLVM-VMBackend-Tests',
	#package : 'LLVM-VMBackend-Tests'
}

{ #category : 'helpers' }
LLVMCanonicalLowerersTest >> assertPhisNamePredecessorsIn: lines description: aString [
	"Every phi must name exactly the blocks that branch to its own block."

	| block predecessors phis |
	predecessors := Dictionary new.
	phis := OrderedCollection new.
	lines do: [ :line |
		(LLVMCanonicalModule parseLabelLine: line)
			ifNotNil: [ :label | block := label ]
			ifNil: [
				(line trimLeft beginsWith: 'br ') ifTrue: [
					(LLVMCanonicalModule extractAllLabelRefsIn: line) do: [ :target |
						(predecessors at: target ifAbsentPut: [ Set new ]) add: block ] ].
				(line includesSubstring: ' = phi ') ifTrue: [ phis add: block -> line ] ] ].
	self deny: phis isEmpty.
	phis do: [ :each |
		self
			assert: (self phiLabelsIn: each value) asSet = (predecessors at: each key)
			description: aString , ' ' , each value ]
]

{ #category : 'helpers' }
LLVMCanonicalLowerersTest >> lowerersDo: aBlock on: irText function: fnName [
	"Evaluate aBlock with the lines each lowerer makes of fnName, and with the name of the lowerer and its mode."

	| module function |
	module := LLVMCanonicalModule fromString: irText.
	function := module functionNamed: fnName.
	#( 0 1 ) do: [ :inTos |
		| state |
		state := ' s' , inTos printString.
		aBlock
			value: (LLVMPass1HandlerLowerer
					 lowerHandlerNamed: 'h'
					 function: function
					 profMap: module profMap
					 inTos: inTos
					 immVal: 0
					 opcode: 10
					 jit: false) lines
			value: 'native' , state.
		#( false true ) do: [ :address32 |
			| compiler |
			compiler := LLVMPass1WasmCompiler new
				            canonicalModule: module;
				            address32: address32;
				            initializeCompilerState;
				            yourself.
			aBlock
				value: (compiler
						 lowerCaseHandlerTag: 'op10'
						 function: function
						 inTos: inTos
						 slotSpec: 0) second
				value: 'wasm address32: ' , address32 printString , state ].
		#( 'x86_64' 'aarch64' ) do: [ :target |
			aBlock
				value: (LLVMPass2StencilCompiler
						 lowerStencilNamed: 'x'
						 function: function
						 profMap: module profMap
						 inTos: inTos
						 callingConvention: (LLVMPass2StencilCompiler callingConventionForTarget: target)
						 target: target
						 fixedSlot: nil
						 fixedFpOff: nil
						 fixedNargs: nil
						 flushOnBranch: false
						 splitColdGeneric: false) lines
				value: 'pass 2 ' , target , state ] ]
]

{ #category : 'helpers' }
LLVMCanonicalLowerersTest >> phiLabelsIn: line [

	^ (line splitOn: $]) allButLast collect: [ :pair |
		  (pair copyAfterLast: $,) trimBoth allButFirst ]
]

{ #category : 'helpers' }
LLVMCanonicalLowerersTest >> stackAfter: lines startingWith: anArray tosInRegister: aBoolean [
	"Run the 64-bit additions, loads, stores and pointer steps of lines on a stack that holds anArray, top first,
	 and answer the stack at the tail call."

	| values memory valueOf bottom |
	memory := Dictionary new.
	anArray withIndexDo: [ :each :i | memory at: 100 + i put: each ].
	bottom := 100 + anArray size.
	values := Dictionary new.
	values at: '%sp' put: 101.
	aBoolean ifTrue: [
		values at: '%tos' put: anArray first; at: '%sp' put: 102 ].
	valueOf := [ :token | values at: token ifAbsent: [ token asInteger ] ].
	lines do: [ :line |
		| tokens |
		tokens := line trimBoth splitOn: ' '.
		tokens := tokens collect: [ :each | each copyWithout: $, ].
		((line includesSubstring: ' = add i64 ') and: [ tokens size = 6 ]) ifTrue: [
			values at: tokens first put: (valueOf value: tokens fifth) + (valueOf value: tokens last) ].
		(line includesSubstring: ' = getelementptr inbounds i64, ptr ') ifTrue: [
			values at: tokens first put: (valueOf value: (tokens at: 7)) + (valueOf value: tokens last) ].
		(line includesSubstring: ' = load i64, ptr ') ifTrue: [
			values at: tokens first put: (memory at: (valueOf value: (tokens at: 6))) ].
		(line trimLeft beginsWith: 'store i64 ') ifTrue: [
			(values includesKey: (tokens at: 5)) ifTrue: [
				memory at: (values at: (tokens at: 5)) put: (valueOf value: tokens third) ] ].
		(line includesSubstring: 'musttail call') ifTrue: [
			| arguments rest |
			arguments := ((line copyAfter: $() copyUpTo: $)) splitOn: ', '.
			arguments := arguments collect: [ :each | each substrings last ].
			rest := ((valueOf value: arguments third) to: bottom) collect: [ :i | memory at: i ].
			^ arguments fifth = 'poison'
				  ifTrue: [ rest ]
				  ifFalse: [ { (valueOf value: arguments fifth) } , rest ] ] ].
	self fail: 'no tail call'
]

{ #category : 'tests' }
LLVMCanonicalLowerersTest >> testCompareWithAValueInTosIsRefused [
	"The compare and the conditional jump go on with an empty tos register, so a value in it would be lost.
	 Pass 2 pushes the boolean itself and has no such limit for the compare."

	| module refused |
	module := LLVMCanonicalModule fromString: 'define dso_local i64 @bc_compare() {
entry:
  tail call void @vm_stack_push(i64 5)
  %r = tail call i64 @vm_cmp_branch_or_push(i32 1, i32 1)
  ret i64 %r
}
define dso_local i64 @bc_jump() {
entry:
  tail call void @vm_stack_push(i64 5)
  %r = tail call i64 @vm_branch_cond_i1(i32 1)
  ret i64 %r
}'.
	refused := {
		           [
		           LLVMPass1HandlerLowerer
			           lowerHandlerNamed: 'h'
			           function: (module functionNamed: 'bc_compare')
			           profMap: module profMap
			           inTos: 0
			           immVal: 0
			           opcode: 10
			           jit: false ].
		           [
		           LLVMPass1WasmCompiler new
			           canonicalModule: module;
			           initializeCompilerState;
			           lowerCaseHandlerTag: 'op10'
			           function: (module functionNamed: 'bc_compare')
			           inTos: 0
			           slotSpec: 0 ].
		           [
		           LLVMPass2StencilCompiler
			           lowerStencilNamed: 'x'
			           function: (module functionNamed: 'bc_jump')
			           profMap: module profMap
			           inTos: 0
			           callingConvention: 'ghccc '
			           target: 'x86_64'
			           fixedSlot: nil
			           fixedFpOff: nil
			           fixedNargs: nil
			           flushOnBranch: false
			           splitColdGeneric: false ] } collect: [ :lowering |
		           [
		           lowering value.
		           false ]
			           on: Error
			           do: [ :error | error messageText includesSubstring: 'requires flushed stack' ] ].
	self assert: refused equals: #( true true true )
]

{ #category : 'tests' }
LLVMCanonicalLowerersTest >> testPhisNameTheLastBlockOfASplitPredecessor [
	"The write barrier and the eden allocation split the block they are in. The phis of the block
	 after it, those of the canonical function and those for sp and tos, must name the last part."

	self
		lowerersDo: [ :lines :description |
			self assertPhisNamePredecessorsIn: lines description: description ]
		on: 'define dso_local i64 @bc_diamond(i1 %cond, i64 %obj, i32 %hdr, i64 %val) {
entry:
  br i1 %cond, label %left, label %right
left:
  %wb = tail call i32 @vm_needs_write_barrier(i64 %obj, i32 %hdr, i64 %val)
  tail call void @vm_stack_push(i64 11)
  br label %join
right:
  %al = tail call i64 @vm_alloc_eden_try(i64 32, i64 16)
  tail call void @vm_stack_push(i64 %al)
  br label %join
join:
  %m = phi i64 [ 111, %left ], [ 222, %right ]
  tail call void @vm_stack_push(i64 %m)
  %r = tail call i64 @vm_dispatch_next(i32 1)
  ret i64 %r
}'
		function: 'bc_diamond'
]

{ #category : 'tests' }
LLVMCanonicalLowerersTest >> testSendsPutTheWholeStackInMemory [
	"The callee finds the receiver and the arguments on the stack, and the selector in the tos register."

	#( 'vm_send_selector(i64 77, i32 0, i32 1)' 'vm_send_selector(i64 77, i32 2, i32 2)'
	   'vm_send_selector(i64 77, i32 5, i32 2)' 'vm_send_super(i64 77, i32 12, i32 2, i32 3)' ) do: [ :send |
		self
			lowerersDo: [ :lines :description |
				(description beginsWith: 'wasm') ifFalse: [
					self
						assert: (self
								 stackAfter: lines
								 startingWith: #( 1001 1002 )
								 tosInRegister: (description endsWith: 's1'))
						equals: #( 77 1001 1002 ) ] ]
			on: 'define dso_local i64 @bc_send() {
entry:
  %r = tail call i64 @' , send , '
  ret i64 %r
}'
			function: 'bc_send' ]
]

{ #category : 'tests' }
LLVMCanonicalLowerersTest >> testStackIntrinsicsKeepTheStackInBothStates [
	"The stack at the end must not depend on whether its top was in memory or in the tos register at the start."

	self
		lowerersDo: [ :lines :description |
			(description beginsWith: 'wasm') ifFalse: [
				self
					assert: (self
							 stackAfter: lines
							 startingWith: #( 1001 1002 1003 )
							 tosInRegister: (description endsWith: 's1'))
					equals: #( 5 9 1003 ) ] ]
		on: 'define dso_local i64 @bc_stack() {
entry:
  %a = tail call i64 @vm_stack_pop()
  tail call void @vm_stack_push(i64 5)
  tail call void @vm_stack_push(i64 %a)
  tail call void @vm_stack_replace_top(i64 7)
  %b = tail call i64 @vm_stack_peek(i32 1)
  tail call void @vm_stack_push(i64 %b)
  tail call void @vm_stack_drop(i32 2)
  tail call void @vm_stack_flush()
  %c = tail call i64 @vm_stack_pop()
  tail call void @vm_stack_replace_top(i64 9)
  tail call void @vm_stack_push(i64 %c)
  %r = tail call i64 @vm_dispatch_next(i32 1)
  ret i64 %r
}'
		function: 'bc_stack'
]

{ #category : 'tests' }
LLVMCanonicalLowerersTest >> testWasmExitsNameTheBlockTheyLeaveFrom [
	"The shared blocks of the WebAssembly interpreter make a phi of the exits recorded for them, so each
	 exit must be recorded with the block that holds its branch, also when an allocation split the block."

	#( 'vm_dispatch_next(i32 1)' 'vm_branch_rel(i32 4, i64 2)' 'vm_branch_back_rel(i32 4, i64 2)'
	   'vm_branch_if_true(i64 9, i32 4, i64 2)' 'vm_branch_if_false(i64 9, i32 4, i64 2)'
	   'vm_send_selector(i64 77, i32 2, i32 2)' 'vm_send_super(i64 77, i32 12, i32 2, i32 3)'
	   'vm_send_closure_value(i32 1)' 'vm_return_method(i64 9)' 'vm_return_block(i64 9)' 'vm_cold_generic()'
	   'vm_cold_arith_mixed()' 'vm_cold_marry_this_context()' 'vm_cold_marry_for_closure(i32 1)'
	   'vm_cold_context_ivar(i32 1)' ) do: [ :terminator |
		#( 0 1 ) do: [ :inTos |
			| module compiler recorded branches block |
			module := LLVMCanonicalModule fromString: 'define dso_local i64 @bc_exit() {
entry:
  %al = tail call i64 @vm_alloc_eden_try(i64 32, i64 16)
  %r = tail call i64 @' , terminator , '
  ret i64 %r
}'.
			compiler := LLVMPass1WasmCompiler new
				            canonicalModule: module;
				            initializeCompilerState;
				            yourself.
			branches := Bag new.
			(compiler
				 lowerCaseHandlerTag: 'op10'
				 function: (module functionNamed: 'bc_exit')
				 inTos: inTos
				 slotSpec: 0) second do: [ :line |
				(LLVMCanonicalModule parseLabelLine: line)
					ifNotNil: [ :label | block := label ]
					ifNil: [
						((line trimLeft beginsWith: 'br label %') and: [ (line includesSubstring: '%h_') not ])
							ifTrue: [ branches add: (line copyAfter: $%) -> block ] ] ].
			recorded := Bag new.
			#( mDispatch mCmpTrue mCmpFalse mRetMethod mRetBlock mSend mSendTag mClosure mColdGenS0 mColdGenS1
			   mColdArithS0 mColdArithS1 mColdMarryTc mColdMarryCl mColdCtxIvar mColdEvents ) do: [ :selector |
				| mergeTarget |
				mergeTarget := compiler perform: selector.
				mergeTarget third do: [ :incoming |
					recorded add: mergeTarget first -> incoming first ] ].
			self deny: recorded isEmpty.
			self assert: recorded equals: branches ] ]
]
