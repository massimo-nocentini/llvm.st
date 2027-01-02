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
