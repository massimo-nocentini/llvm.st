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
LLVMCanonicalLowerersTest >> argumentCountAddress [

	^ 16r4800
]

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
LLVMCanonicalLowerersTest >> exitOf: machine compiler: aWasmCompilerOrNil [
	"Answer how the handler or the stencil was left: #next, #jump or the kind of cold code, and the stack there, top first."

	| state name ip sp tosInRegister stack kind |
	state := self stateOf: machine compiler: aWasmCompilerOrNil.
	name := machine target.
	ip := state first.
	sp := state second.
	tosInRegister := (name includesSubstring: '_s1') or: [
		                 (#( '@__vm_hole_fallthrough' '@__vm_hole_target' ) includes: name) and: [ state third ~= #poison ] ].
	kind := name.
	name = '@__vm_hole_fallthrough' ifTrue: [ kind := #next ].
	name = '@__vm_hole_target' ifTrue: [ kind := #jump ].
	((name beginsWith: '@vm_dispatch_s') or: [ name = 'dispatch' ]) ifTrue: [
		| bytecode |
		bytecode := machine integerAt: ip size: 1.
		name = 'dispatch'
			ifTrue: [
				self assert: state last \\ 256 equals: bytecode.
				tosInRegister := state last >= 256 ]
			ifFalse: [ self assert: (name copyAfter: $+) equals: (bytecode * 8) printString ].
		kind := ip = (self ipAddress + 2)
			        ifTrue: [ #next ]
			        ifFalse: [
				        ip = (self ipAddress + 6)
					        ifTrue: [ #jump ]
					        ifFalse: [ ip ] ] ].
	{
		('generic' -> self ipAddress).
		('arith' -> self ipAddress).
		('events' -> (self ipAddress + 6)) } do: [ :each |
		(name includesSubstring: each key) ifTrue: [
			self assert: ip equals: each value.
			kind := each key asSymbol ] ].
	stack := (sp to: self stackBottom - 8 by: 8) collect: [ :address | machine wordAt: address ].
	tosInRegister ifTrue: [ stack := { state third } , stack ].
	^ kind -> stack
]

{ #category : 'helpers' }
LLVMCanonicalLowerersTest >> exitValuesOf: machine compiler: aWasmCompiler [
	"What the exit through a shared block of the WebAssembly interpreter passes to the phis of that block."

	| mergeTarget |
	mergeTarget := #( mDispatch mSend mSendTag mColdGenS0 mColdGenS1 mColdArithS0 mColdArithS1 mColdEvents ) collect: [ :each |
		               aWasmCompiler perform: each ].
	mergeTarget := mergeTarget detect: [ :each | each first = machine target ].
	^ (mergeTarget third detect: [ :each | each first = machine block ]) second collect: [ :each |
		  machine valueOf: each ]
]

{ #category : 'helpers' }
LLVMCanonicalLowerersTest >> exitsOf: irText function: fnName stack: anArray do: aBlock [

	self
		exitsOf: irText
		function: fnName
		stack: anArray
		prepare: [ :machine |  ]
		do: aBlock
]

{ #category : 'helpers' }
LLVMCanonicalLowerersTest >> exitsOf: irText function: fnName stack: anArray prepare: prepareBlock do: aBlock [
	"Run what each lowerer makes of fnName, a bytecode of two bytes, on a stack that holds anArray, top first.
	 prepareBlock takes the machine before. Evaluate aBlock with the exit, the machine, the name of the lowerer and the
	 WebAssembly compiler or nil."

	self
		lowerersDo: [ :lines :description :compilerOrNil |
			| machine |
			machine := self machineWithStack: anArray tosInRegister: (description endsWith: 's1').
			prepareBlock value: machine.
			compilerOrNil
				ifNil: [ machine run: lines ]
				ifNotNil: [ machine run: lines from: lines first allButLast ].
			aBlock
				cull: (self exitOf: machine compiler: compilerOrNil)
				cull: machine
				cull: description
				cull: compilerOrNil ]
		on: irText
		function: fnName
]

{ #category : 'helpers' }
LLVMCanonicalLowerersTest >> falseOop [

	^ 16r7010
]

{ #category : 'helpers' }
LLVMCanonicalLowerersTest >> ipAddress [

	^ 16r6010
]

{ #category : 'helpers' }
LLVMCanonicalLowerersTest >> lowerersDo: aBlock on: irText function: fnName [
	"Evaluate aBlock with the lines each lowerer makes of fnName, with the name of the lowerer and its mode, and with the
	 WebAssembly compiler, which knows the values of the exits."

	| module function |
	module := LLVMCanonicalModule fromString: irText.
	function := module functionNamed: fnName.
	#( 0 1 ) do: [ :inTos |
		| state |
		state := ' s' , inTos printString.
		aBlock
			cull: (LLVMPass1HandlerLowerer
					 lowerHandlerNamed: 'h'
					 function: function
					 profMap: module profMap
					 inTos: inTos
					 immVal: 0
					 opcode: 10
					 jit: false) lines
			cull: 'native' , state
			cull: nil.
		#( false true ) do: [ :address32 |
			| compiler |
			compiler := LLVMPass1WasmCompiler new
				            canonicalModule: module;
				            address32: address32;
				            initializeCompilerState;
				            yourself.
			aBlock
				cull: (compiler
						 lowerCaseHandlerTag: 'op10'
						 function: function
						 inTos: inTos
						 slotSpec: 0) second
				cull: 'wasm address32: ' , address32 printString , state
				cull: compiler ].
		#( 'x86_64' 'aarch64' ) do: [ :target |
			aBlock
				cull: (LLVMPass2StencilCompiler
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
				cull: 'pass 2 ' , target , state
				cull: nil ] ]
]

{ #category : 'helpers' }
LLVMCanonicalLowerersTest >> machineWithStack: anArray tosInRegister: aBoolean [

	| machine top |
	machine := LLVMIrMachine new.
	top := self stackBottom - (anArray size * 8).
	anArray withIndexDo: [ :each :i | machine wordAt: top + (i - 1 * 8) put: each ].
	aBoolean ifTrue: [
		machine
			wordAt: top put: 999;
			valueOf: '%tos' put: anArray first ].
	0 to: 15 do: [ :i | machine integerAt: self ipAddress + i size: 1 put: 100 + i ].
	machine
		valueOf: '%sp' put: (aBoolean
				 ifTrue: [ top + 8 ]
				 ifFalse: [ top ]);
		valueOf: '%ip' put: self ipAddress;
		valueOf: '%fp' put: 16r5000;
		valueOf: '%fpb' put: 16r5000;
		valueOf: '%method' put: self ipAddress - 16;
		valueOf: '%vm' put: self vmAddress;
		immediate: 'cur_ip_off' put: 16;
		immediate: 'caller_ip_off' put: 18;
		immediate: 'target_ip_off' put: 22;
		wordAt: self vmAddress + LLVMHotStateOffsets offStackLimP put: self stackLimitAddress;
		valueOf: '%vm_limp' put: self stackLimitAddress;
		integerAt: (machine valueOf: '@ioHeartbeatPollCountdown') size: 4 put: 100;
		wordAt: self vmAddress + LLVMHotStateOffsets offArgcP put: self argumentCountAddress;
		valueOf: '%vm_true' put: self trueOop;
		valueOf: '%vm_false' put: self falseOop;
		wordAt: self vmAddress + LLVMHotStateOffsets offTrue put: self trueOop;
		wordAt: self vmAddress + LLVMHotStateOffsets offFalse put: self falseOop.
	aBoolean ifFalse: [ machine valueOf: '%tos' put: #poison ].
	^ machine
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

{ #category : 'helpers' }
LLVMCanonicalLowerersTest >> stackBottom [
	"The address after the last slot."

	^ 16r3000
]

{ #category : 'helpers' }
LLVMCanonicalLowerersTest >> stackLimitAddress [

	^ 16r4900
]

{ #category : 'helpers' }
LLVMCanonicalLowerersTest >> stateOf: machine compiler: aWasmCompilerOrNil [
	"Answer ip, sp and tos at the exit, and for the dispatch of the WebAssembly interpreter the number of the next case."

	| values |
	aWasmCompilerOrNil ifNil: [
		^ { machine arguments second. machine arguments third. machine arguments fifth } ].
	values := self exitValuesOf: machine compiler: aWasmCompilerOrNil.
	machine target = 'dispatch' ifTrue: [ ^ { values first. values second. values fourth. values sixth } ].
	^ { values first. values second. (values at: 5 ifAbsent: [ nil ]) }
]

{ #category : 'tests' }
LLVMCanonicalLowerersTest >> testAtCacheEntryIsTheOneOfTheInterpreter [
	"The handlers look in the cache that the C code of interp.c fills, so both must go by the same constants."

	| source constantNamed |
	source := LLVMInterpPreparer
		          prepareInterpSource: LLVMCanonicalAndInterpPreparerTest new syntheticInterpSource
		          bridgeDir: '/vm/llvmir'
		          withJIT: false
		          withAOT: false.
	constantNamed := [ :name |
		                 | text |
		                 text := ((source lines detect: [ :line | line beginsWith: '#define ' , name , ' ' ]) substrings: ' ') last.
		                 (text beginsWith: '0x')
			                 ifTrue: [ Integer readFrom: (text allButFirst: 2) base: 16 ]
			                 ifFalse: [ text asInteger ] ].
	#( 16r8008 16r81F8 16r8200 16r12345678 ) do: [ :receiver |
		#( 0 1 ) do: [ :isPut |
			| index |
			index := ((receiver bitShift: -1) bitAnd: (constantNamed value: 'AtCacheMask'))
			         + (isPut * (constantNamed value: 'AtPutBase')).
			self
				exitsOf: 'define dso_local i64 @bc_entry() {
entry:
  %v = tail call i64 @vm_stack_pop()
  %e = tail call ptr @vm_at_cache_entry(i64 %v, i32 ' , isPut printString , ')
  %i = ptrtoint ptr %e to i64
  tail call void @vm_stack_push(i64 %i)
  %r = tail call i64 @vm_dispatch_next(i32 2)
  ret i64 %r
}'
				function: 'bc_entry'
				stack: { receiver }
				prepare: [ :machine | machine wordAt: self vmAddress + LLVMHotStateOffsets offAc put: 16r9000 ]
				do: [ :exit :machine :description |
					self
						assert: description , ' ' , exit value first printString
						equals: description , ' ' , (16r9000 + (index * 8)) printString ] ] ]
]

{ #category : 'tests' }
LLVMCanonicalLowerersTest >> testBackwardJumpsKeepTheStackForTheEvents [
	"The jump stops for events when the stack pointer is under the limit. The whole stack is then in memory and ip at the target."

	#( #jump #events ) do: [ :expected |
		self
			exitsOf: 'define dso_local i64 @bc_loop() {
entry:
  tail call void @vm_stack_push(i64 5)
  %r = tail call i64 @vm_branch_back_rel(i32 4, i32 2)
  ret i64 %r
}'
			function: 'bc_loop'
			stack: #( 1001 1002 )
			prepare: [ :machine |
				machine wordAt: self stackLimitAddress put: (expected = #jump
						 ifTrue: [ 0 ]
						 ifFalse: [ self stackBottom ]) ]
			do: [ :exit :machine :description |
				self assert: description , ' ' , exit printString equals: description , ' ' , (expected -> { 5. 1001. 1002 }) printString ] ]
]

{ #category : 'tests' }
LLVMCanonicalLowerersTest >> testBlocksMeetWithTheStackOfThePredecessor [

	{
		(1 -> #( 11 1002 )).
		(0 -> #( 22 1002 )) } do: [ :each |
		self
			exitsOf: 'define dso_local i64 @bc_meet() {
entry:
  %v = tail call i64 @vm_stack_pop()
  %c = trunc i64 %v to i1
  br i1 %c, label %left, label %right
left:
  tail call void @vm_stack_push(i64 11)
  br label %join
right:
  tail call void @vm_stack_push(i64 22)
  br label %join
join:
  %r = tail call i64 @vm_dispatch_next(i32 2)
  ret i64 %r
}'
			function: 'bc_meet'
			stack: { each key. 1002 }
			do: [ :exit :machine :description |
				self assert: description , ' ' , exit printString equals: description , ' ' , (#next -> each value) printString ] ]
]

{ #category : 'tests' }
LLVMCanonicalLowerersTest >> testColdExitsKeepTheStack [
	"The interpreter does the bytecode again from its start. It finds the top where the name of the exit says it is."

	#( 'generic' 'arith_mixed' ) do: [ :kind |
		#( '  tail call void @vm_stack_push(i64 5)' '  tail call void @vm_stack_flush()' '' ) do: [ :before |
			self
				exitsOf: 'define dso_local i64 @bc_cold() {
entry:
' , before , '
  %r = tail call i64 @vm_cold_' , kind , '()
  ret i64 %r
}'
				function: 'bc_cold'
				stack: #( 1001 1002 )
				do: [ :exit :machine :description |
					self
						assert: description , ' ' , exit printString
						equals: description , ' ' , ((kind copyUpTo: $_) asSymbol -> ((before includesSubstring: 'push')
									  ifTrue: [ { 5. 1001. 1002 } ]
									  ifFalse: [ { 1001. 1002 } ])) printString ] ] ]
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
LLVMCanonicalLowerersTest >> testConditionalJumpsDropTheirOperand [
	"Taken or not, the jump removes the Boolean. Anything else is left for #mustBeBoolean, with ip and stack as they were."

	#( 'vm_branch_if_true' 'vm_branch_if_false' ) do: [ :name |
		{
			(self trueOop -> (name = 'vm_branch_if_true')).
			(self falseOop -> (name = 'vm_branch_if_false')).
			(77 -> nil) } do: [ :each |
			self
				exitsOf: 'define dso_local i64 @bc_jump() {
entry:
  %v = tail call i64 @vm_stack_peek(i32 0)
  %r = tail call i64 @' , name , '(i64 %v, i32 4, i32 2)
  ret i64 %r
}'
				function: 'bc_jump'
				stack: { each key. 1001. 1002 }
				do: [ :exit :machine :description |
					self
						assert: description , ' ' , exit printString
						equals: description , ' ' , (each value
								 ifNil: [ #generic -> { 77. 1001. 1002 } ]
								 ifNotNil: [ :jumps |
									 (jumps
										  ifTrue: [ #jump ]
										  ifFalse: [ #next ]) -> #( 1001 1002 ) ]) printString ] ] ]
]

{ #category : 'tests' }
LLVMCanonicalLowerersTest >> testEdenAllocationLeavesTheHeadroom [
	"The object and the bytes the caller asks for after it must both fit under the threshold. An allocation that does not
	 fit answers 0 and takes nothing."

	#( #( 16 48 true ) #( 16 47 false ) #( 0 32 true ) #( 0 31 false ) ) do: [ :each |
		| start |
		start := 16r8000.
		self
			exitsOf: 'define dso_local i64 @bc_new() {
entry:
  %al = tail call i64 @vm_alloc_eden_try(i64 32, i64 ' , each first printString , ')
  tail call void @vm_stack_push(i64 %al)
  %r = tail call i64 @vm_dispatch_next(i32 2)
  ret i64 %r
}'
			function: 'bc_new'
			stack: #( 1001 )
			prepare: [ :machine |
				machine
					wordAt: self vmAddress + LLVMHotStateOffsets offFreeStartP put: 16r4A00;
					wordAt: self vmAddress + LLVMHotStateOffsets offScavThrP put: 16r4A08;
					wordAt: 16r4A00 put: start;
					wordAt: 16r4A08 put: start + each second ]
			do: [ :exit :machine :description |
				self assert: exit value first equals: (each third
						 ifTrue: [ start ]
						 ifFalse: [ 0 ]).
				self assert: (machine wordAt: 16r4A00) equals: (each third
						 ifTrue: [ start + 32 ]
						 ifFalse: [ start ]) ] ]
]

{ #category : 'tests' }
LLVMCanonicalLowerersTest >> testPeekReadsTheSlotAtItsDepth [

	#( 1001 1002 1003 ) withIndexDo: [ :expected :i |
		self
			exitsOf: 'define dso_local i64 @bc_peek() {
entry:
  %v = tail call i64 @vm_stack_peek(i32 ' , (i - 1) printString , ')
  tail call void @vm_stack_push(i64 %v)
  %r = tail call i64 @vm_dispatch_next(i32 2)
  ret i64 %r
}'
			function: 'bc_peek'
			stack: #( 1001 1002 1003 )
			do: [ :exit :machine :description |
				self
					assert: description , ' ' , exit printString
					equals: description , ' ' , (#next -> { expected. 1001. 1002. 1003 }) printString ] ]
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
LLVMCanonicalLowerersTest >> testSendsPassTheReturnAddressAndTheCount [
	"The caller goes on after the last byte of the send. The count is in the name of the shared code or in the argument
	 count of the interpreter; the tag of a super send is where the shared send reads it, at outTos."

	#( #( 'vm_send_selector(i64 77, i32 2, i32 3)' 2 nil )
	   #( 'vm_send_selector(i64 77, i32 5, i32 3)' 5 nil )
	   #( 'vm_send_super(i64 77, i32 12, i32 2, i32 3)' 2 12 ) ) do: [ :each |
		self
			exitsOf: 'define dso_local i64 @bc_send() {
entry:
  %r = tail call i64 @' , each first , '
  ret i64 %r
}'
			function: 'bc_send'
			stack: #( 1001 1002 1003 1004 1005 1006 )
			do: [ :exit :machine :description :compilerOrNil |
				| found |
				found := compilerOrNil
					         ifNotNil: [
						         | values |
						         values := self exitValuesOf: machine compiler: compilerOrNil.
						         { values first. (values at: 5). (values at: 6). (values at: 8 ifAbsent: [ nil ]) } ]
					         ifNil: [
						         {
							         machine arguments second.
							         machine arguments fifth.
							         (machine target last isDigit
								          ifTrue: [ machine target last digitValue ]
								          ifFalse: [ machine wordAt: self argumentCountAddress ]).
							         (each third ifNotNil: [ machine wordAt: self vmAddress + LLVMHotStateOffsets offOutTos ]) } ].
				self
					assert: description , ' ' , found printString
					equals: description , ' ' , {
							self ipAddress + 2.
							77.
							each second.
							each third } printString ] ]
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

{ #category : 'helpers' }
LLVMCanonicalLowerersTest >> trueOop [

	^ 16r7000
]

{ #category : 'helpers' }
LLVMCanonicalLowerersTest >> vmAddress [

	^ 16r4000
]
