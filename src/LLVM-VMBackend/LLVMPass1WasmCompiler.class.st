"
Pure-Smalltalk Pass 1 WebAssembly Backend (`LLVMPass1WasmCompiler`) of the Unified
LLVM IR Instruction Representation for Pharo's Emscripten StackVM, porting
the former Python tool `lower_pass1_wasm.py`.

Lowers `canonical.ll` (`LLVMCanonicalModule`) into a single-loop reducible WebAssembly
`br_table` interpreter (`@llvmir_trampoline_run`) with:
- Single loop header (`dispatch:`) handling both TOS=0 (cases `0..255`) and TOS=1
  (cases `256..511`) in one WebAssembly `switch`/`br_table` (zero irreducible CFG);
- 6 hot VM registers in Wasm SSA locals (`%ip`, `%sp`, `%fpb`, `%tos`, `%method`, `%bc`)
  with biased `%fpb = %fp - 128` folding StackPage frame slots and short temps `0..11`
  into non-negative constant offsets;
- `--address32` (`address32: true`) native `i32` Wasm SSA address locals (`%ip`, `%sp`,
  `%fpb`, `%vm_mc`, `%vm_limp`) vs 64-bit `ptr` memory64 mode (`address32: false`);
- Compact grouped slot-masked handler families for lit/send/jump/store families;
- `--aot` (`withAOT: true`) Pass-3 WebAssembly Entry-0 and OSR dispatch hooks;
- Zero `nounwind`/`noreturn` on Wasm functions/declarations that can unwind via
  Emscripten SjLj `longjmp`, and wrapping `sub i32` `@ioHeartbeatPollCountdown`
  polling on backward jumps and method/closure activations.
"
Class {
	#name : 'LLVMPass1WasmCompiler',
	#superclass : 'Object',
	#instVars : [
		'canonicalModule',
		'address32',
		'withAOT',
		'allowPartialOpcodeTable',
		'targetDatalayout',
		'targetTriple',
		'tgTop',
		'aty',
		'nullAddr',
		'mDispatch',
		'mCmpTrue',
		'mCmpFalse',
		'mRetMethod',
		'mRetBlock',
		'mSend',
		'mSendTag',
		'mClosure',
		'mColdGenS1',
		'mColdGenS0',
		'mColdArithS1',
		'mColdArithS0',
		'mColdFbox',
		'mColdMarryTc',
		'mColdMarryCl',
		'mColdCtxIvar',
		'mColdOverflow',
		'mColdEvents',
		'mColdAotEnter',
		'mColdReturn',
		'mColdSendMiss',
		'mColdCallPrim',
		'mColdExecMethod'
	],
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'compiling' }
LLVMPass1WasmCompiler class >> compileCanonicalFile: canonicalPath address32: addr32Bool withAOT: aotBool [
	"Compile canonicalPath to Pass-1 WebAssembly interpreter LLVM IR String."

	| ref text |
	ref := canonicalPath asFileReference.
	text := ref readStreamEncoded: 'utf8' do: [ :rs | rs contents ].
	^ self
		  compileCanonicalString: text
		  address32: addr32Bool
		  withAOT: aotBool
]

{ #category : 'compiling' }
LLVMPass1WasmCompiler class >> compileCanonicalFile: canonicalPath address32: addr32Bool withAOT: aotBool to: outputPath [
	"Compile canonicalPath to Pass-1 WebAssembly interpreter LLVM IR and write UTF-8 LF to outputPath only if new or changed."

	| irText outRef prev |
	irText := self
		          compileCanonicalFile: canonicalPath
		          address32: addr32Bool
		          withAOT: aotBool.
	outRef := outputPath asFileReference.
	prev := outRef exists
		        ifTrue: [ outRef readStreamEncoded: 'utf8' do: [ :rs | rs contents ] ]
		        ifFalse: [ nil ].
	prev = irText ifFalse: [
		outRef parent ensureCreateDirectory.
		outRef exists ifTrue: [ outRef ensureDelete ].
		outRef writeStreamEncoded: 'utf8' do: [ :ws | ws nextPutAll: irText ] ].
	^ irText
]

{ #category : 'compiling' }
LLVMPass1WasmCompiler class >> compileCanonicalModule: anLLVMCanonicalModule canonicalHeaderText: headerOrFullText address32: addr32Bool withAOT: aotBool [
	"Compile a parsed LLVMCanonicalModule to Pass-1 WebAssembly interpreter LLVM IR String, inheriting wasm64 target datalayout/triple from headerOrFullText when present."

	| dlAndTr |
	dlAndTr := self extractTargetDatalayoutAndTripleFrom: headerOrFullText.
	^ self new
		  canonicalModule: anLLVMCanonicalModule;
		  address32: addr32Bool;
		  withAOT: aotBool;
		  targetDatalayout: dlAndTr first;
		  targetTriple: dlAndTr second;
		  compile
]

{ #category : 'compiling' }
LLVMPass1WasmCompiler class >> compileCanonicalString: canonicalIrString address32: addr32Bool withAOT: aotBool [
	"Compile canonicalIrString to Pass-1 WebAssembly interpreter LLVM IR String."

	^ self
		  compileCanonicalModule: (LLVMCanonicalModule fromString: canonicalIrString)
		  canonicalHeaderText: canonicalIrString
		  address32: addr32Bool
		  withAOT: aotBool
]

{ #category : 'compiling - testing' }
LLVMPass1WasmCompiler class >> compilePartialCanonicalString: canonicalIrString address32: addr32Bool withAOT: aotBool [
	"Test-only helper compiling a synthetic subset canonical.ll without requiring all 234 SistaV1 opcodes."

	| dlAndTr |
	dlAndTr := self extractTargetDatalayoutAndTripleFrom: canonicalIrString.
	^ self new
		  canonicalModule: (LLVMCanonicalModule fromString: canonicalIrString);
		  address32: addr32Bool;
		  withAOT: aotBool;
		  allowPartialOpcodeTable: true;
		  targetDatalayout: dlAndTr first;
		  targetTriple: dlAndTr second;
		  compile
]

{ #category : 'private' }
LLVMPass1WasmCompiler class >> extractFirstQuotedIn: aLine startingAt: startIndex [

	| closeIdx |
	closeIdx := aLine indexOf: $" startingAt: startIndex.
	closeIdx = 0 ifTrue: [ ^ nil ].
	^ aLine copyFrom: startIndex to: closeIdx - 1
]

{ #category : 'targets' }
LLVMPass1WasmCompiler class >> extractTargetDatalayoutAndTripleFrom: headerOrFullText [
	"Inherit target datalayout and triple from canonical.ll when produced for wasm64 (e.g. emcc -m64); otherwise default to wasm64-unknown-emscripten."

	| dl tr canDl canTr dlPrefix trPrefix |
	dl := self wasm64Datalayout.
	tr := self wasm64Triple.
	(headerOrFullText isNil or: [ headerOrFullText isEmpty ]) ifTrue: [ ^ { dl. tr } ].
	dlPrefix := 'target datalayout = "'.
	trPrefix := 'target triple = "'.
	headerOrFullText linesDo: [ :ln |
		(ln beginsWith: dlPrefix)
			ifTrue: [ canDl := self extractFirstQuotedIn: ln startingAt: dlPrefix size + 1 ]
			ifFalse: [
				(ln beginsWith: trPrefix)
					ifTrue: [ canTr := self extractFirstQuotedIn: ln startingAt: trPrefix size + 1 ]
					ifFalse: [
						(ln beginsWith: 'define ') ifTrue: [
							(canDl isNotNil and: [
								 canTr isNotNil and: [ canTr asLowercase includesSubstring: 'wasm64' ] ])
								ifTrue: [ ^ { canDl. canTr } ].
							^ { dl. tr } ] ] ] ].
	(canDl isNotNil and: [
		 canTr isNotNil and: [ canTr asLowercase includesSubstring: 'wasm64' ] ])
		ifTrue: [ ^ { canDl. canTr } ].
	^ { dl. tr }
]

{ #category : 'constants' }
LLVMPass1WasmCompiler class >> fpBias [

	^ 128
]

{ #category : 'specs' }
LLVMPass1WasmCompiler class >> groupedFamilies [
	"Families grouped into one shared case block per TOS state (extracting slot from %bc)."

	^ {
		  { 'push_lit_var'. 'bc_push_lit_var'. (16 to: 31) asArray. 'mask15' }.
		  { 'push_lit'. 'bc_push_lit'. (32 to: 63) asArray. 'mask31' }.
		  { 'send_special'. 'bc_send_special'. #( 115 116 117 123 124 125 ). 'sub96' }.
		  { 'send_lit_0'. 'bc_send_lit_0'. (128 to: 143) asArray. 'mask15' }.
		  { 'send_lit_1'. 'bc_send_lit_1'. (144 to: 159) asArray. 'mask15' }.
		  { 'send_lit_2'. 'bc_send_lit_2'. (160 to: 175) asArray. 'mask15' }.
		  { 'jump_short'. 'bc_jump_short'. (176 to: 183) asArray. 'mask7' }.
		  { 'jump_true_short'. 'bc_jump_true_short'. (184 to: 191) asArray. 'mask7' }.
		  { 'jump_false_short'. 'bc_jump_false_short'. (192 to: 199) asArray. 'mask7' }.
		  { 'pop_store_ivar'. 'bc_pop_store_ivar'. (200 to: 207) asArray. 'mask7' }
	  }
]

{ #category : 'constants' }
LLVMPass1WasmCompiler class >> wasm64Datalayout [

	^ 'e-m:e-p:64:64-p10:8:8-p20:8:8-i64:64-i128:128-f128:64-n32:64-S128-ni:1:10:20'
]

{ #category : 'constants' }
LLVMPass1WasmCompiler class >> wasm64Triple [

	^ 'wasm64-unknown-emscripten'
]

{ #category : 'address helpers' }
LLVMPass1WasmCompiler >> addrAddConst: a delta: delta tg: aTg into: out [

	| r |
	delta = 0 ifTrue: [ ^ a ].
	r := aTg next: 'aa'.
	address32
		ifTrue: [ out add: '  ' , r , ' = add i32 ' , a , ', ' , delta printString ]
		ifFalse: [ out add: '  ' , r , ' = getelementptr i8, ptr ' , a , ', i64 ' , delta printString ].
	^ r
]

{ #category : 'address helpers' }
LLVMPass1WasmCompiler >> addrAddI32: a delta: d32 signed: signedBool tg: aTg into: out [

	| r d64 op |
	r := aTg next: 'ad'.
	address32
		ifTrue: [ out add: '  ' , r , ' = add i32 ' , a , ', ' , d32 ]
		ifFalse: [
			d64 := aTg next: 'ad64'.
			op := signedBool
				      ifTrue: [ 'sext' ]
				      ifFalse: [ 'zext' ].
			out add: '  ' , d64 , ' = ' , op , ' i32 ' , d32 , ' to i64'.
			out add: '  ' , r , ' = getelementptr i8, ptr ' , a , ', i64 ' , d64 ].
	^ r
]

{ #category : 'address helpers' }
LLVMPass1WasmCompiler >> addrAddI32: a delta: d32 tg: aTg into: out [

	^ self
		  addrAddI32: a
		  delta: d32
		  signed: false
		  tg: aTg
		  into: out
]

{ #category : 'address helpers' }
LLVMPass1WasmCompiler >> addrAddI64: a delta: d64 tg: aTg into: out [

	| r d32 |
	r := aTg next: 'a6'.
	address32
		ifTrue: [
			d32 := aTg next: 'd32'.
			out add: '  ' , d32 , ' = trunc i64 ' , d64 , ' to i32'.
			out add: '  ' , r , ' = add i32 ' , a , ', ' , d32 ]
		ifFalse: [ out add: '  ' , r , ' = getelementptr i8, ptr ' , a , ', i64 ' , d64 ].
	^ r
]

{ #category : 'address helpers' }
LLVMPass1WasmCompiler >> addrIsNull: a tg: aTg into: out [

	| r |
	r := aTg next: 'isnul'.
	address32
		ifTrue: [ out add: '  ' , r , ' = icmp eq i32 ' , a , ', 0' ]
		ifFalse: [ out add: '  ' , r , ' = icmp eq ptr ' , a , ', null' ].
	^ r
]

{ #category : 'address helpers' }
LLVMPass1WasmCompiler >> addrKeep: a tg: aTg into: out [

	| r |
	r := aTg next: 'kp'.
	out add: '  ' , r , ' = call ' , aty , ' asm "", "=r,0"(' , aty , ' ' , a , ')'.
	^ r
]

{ #category : 'address helpers' }
LLVMPass1WasmCompiler >> addrLdAddrFrom: a offset: constOff dst: dstOrNil tg: aTg into: out [
	"Load a pointer/address stored at (a + constOff) directly as ATY (i32 load in address32)."

	| p r |
	p := self addrToPtr: a offset: constOff tg: aTg into: out.
	r := dstOrNil ifNil: [ aTg next: 'lda' ].
	address32
		ifTrue: [ out add: '  ' , r , ' = load i32, ptr ' , p , ', align 4' ]
		ifFalse: [ out add: '  ' , r , ' = load ptr, ptr ' , p , ', align 8' ].
	^ r
]

{ #category : 'address helpers' }
LLVMPass1WasmCompiler >> addrLdAddrFrom: a offset: constOff tg: aTg into: out [

	^ self
		  addrLdAddrFrom: a
		  offset: constOff
		  dst: nil
		  tg: aTg
		  into: out
]

{ #category : 'address helpers' }
LLVMPass1WasmCompiler >> addrLdType: ty from: a offset: constOff align: align dst: dstOrNil tg: aTg into: out [

	| p r |
	p := self addrToPtr: a offset: constOff tg: aTg into: out.
	r := dstOrNil ifNil: [ aTg next: 'ld' ].
	out add: '  ' , r , ' = load ' , ty , ', ptr ' , p , ', align ' , align printString.
	^ r
]

{ #category : 'address helpers' }
LLVMPass1WasmCompiler >> addrLdType: ty from: a offset: constOff align: align tg: aTg into: out [

	^ self
		  addrLdType: ty
		  from: a
		  offset: constOff
		  align: align
		  dst: nil
		  tg: aTg
		  into: out
]

{ #category : 'address helpers' }
LLVMPass1WasmCompiler >> addrStAddr: valA to: a offset: constOff tg: aTg into: out [
	"Store a 64-bit pointer/address slot at (a + constOff) from hot address valA."

	| p v64 |
	p := self addrToPtr: a offset: constOff tg: aTg into: out.
	address32
		ifTrue: [
			v64 := aTg next: 'va64'.
			out add: '  ' , v64 , ' = zext i32 ' , valA , ' to i64'.
			out add: '  store i64 ' , v64 , ', ptr ' , p , ', align 8' ]
		ifFalse: [ out add: '  store ptr ' , valA , ', ptr ' , p , ', align 8' ]
]

{ #category : 'address helpers' }
LLVMPass1WasmCompiler >> addrStType: ty value: val to: a offset: constOff align: align tg: aTg into: out [

	| p |
	p := self addrToPtr: a offset: constOff tg: aTg into: out.
	out add: '  store ' , ty , ' ' , val , ', ptr ' , p , ', align ' , align printString
]

{ #category : 'address helpers' }
LLVMPass1WasmCompiler >> addrToPtr: a offset: constOff tg: aTg into: out [
	"Convert hot address a + non-negative constOff into a ptr for load/store."

	| a64 p0 p |
	address32
		ifTrue: [
			a64 := aTg next: 'a64'.
			p0 := aTg next: 'p0'.
			out add: '  ' , a64 , ' = zext i32 ' , a , ' to i64'.
			out add: '  ' , p0 , ' = inttoptr i64 ' , a64 , ' to ptr'.
			constOff = 0 ifTrue: [ ^ p0 ].
			p := aTg next: 'p'.
			out add: '  ' , p , ' = getelementptr i8, ptr ' , p0 , ', i64 ' , constOff printString.
			^ p ]
		ifFalse: [
			constOff = 0 ifTrue: [ ^ a ].
			p := aTg next: 'p'.
			out add: '  ' , p , ' = getelementptr i8, ptr ' , a , ', i64 ' , constOff printString.
			^ p ]
]

{ #category : 'address helpers' }
LLVMPass1WasmCompiler >> addrUlt: a with: b tg: aTg into: out [

	| r |
	r := aTg next: 'ault'.
	out add: '  ' , r , ' = icmp ult ' , aty , ' ' , a , ', ' , b.
	^ r
]

{ #category : 'accessing' }
LLVMPass1WasmCompiler >> address32 [

	^ address32
]

{ #category : 'accessing' }
LLVMPass1WasmCompiler >> address32: aBoolean [

	address32 := aBoolean
]

{ #category : 'accessing' }
LLVMPass1WasmCompiler >> allowPartialOpcodeTable [

	^ allowPartialOpcodeTable
]

{ #category : 'accessing' }
LLVMPass1WasmCompiler >> allowPartialOpcodeTable: aBoolean [

	allowPartialOpcodeTable := aBoolean
]

{ #category : 'accessing' }
LLVMPass1WasmCompiler >> aty [

	^ aty
]

{ #category : 'merge targets' }
LLVMPass1WasmCompiler >> branchMerge: aMergeTarget from: fromLbl values: valuesArray into: outLines [

	| params |
	params := aMergeTarget at: 2.
	valuesArray size = params size ifFalse: [
		self error:
			'MergeTarget ' , (aMergeTarget at: 1) , ': expected ' , params size printString
			, ' vals, got ' , valuesArray size printString ].
	(aMergeTarget at: 3) add: { fromLbl. valuesArray }.
	outLines add: '  br label %' , (aMergeTarget at: 1)
]

{ #category : 'accessing' }
LLVMPass1WasmCompiler >> canonicalModule [

	^ canonicalModule
]

{ #category : 'accessing' }
LLVMPass1WasmCompiler >> canonicalModule: anLLVMCanonicalModule [

	canonicalModule := anLLVMCanonicalModule
]

{ #category : 'compiling' }
LLVMPass1WasmCompiler >> compile [

	| groupedOps opcodeTable sortedOps switchCases handlerBlocks sharedBlocks coldBlocks entryLines dispatchLines moduleOut |
	self initializeCompilerState.

	groupedOps := Set new.
	self class groupedFamilies do: [ :famSpec |
		groupedOps addAll: (famSpec at: 3) ].
	opcodeTable := LLVMHotStateOffsets opcodeTable.
	sortedOps := opcodeTable keys sorted.

	switchCases := OrderedCollection new: 512.
	handlerBlocks := OrderedCollection new: 12000.

	#( 0 1 ) do: [ :inTos |
		| bias |
		bias := inTos = 1
			        ifTrue: [ 256 ]
			        ifFalse: [ 0 ].
		self class groupedFamilies do: [ :famSpec |
			| fam cfnName ops spec cf |
			fam := famSpec at: 1.
			cfnName := famSpec at: 2.
			ops := famSpec at: 3.
			spec := famSpec at: 4.
			cf := canonicalModule functionNamed: cfnName ifAbsent: [ nil ].
			cf
				ifNotNil: [
					| res entryLbl |
					res := self
						       lowerCaseHandlerTag: fam
						       function: cf
						       inTos: inTos
						       slotSpec: spec.
					entryLbl := res at: 1.
					handlerBlocks addAll: (res at: 2).
					ops do: [ :op | switchCases add: { op + bias. entryLbl } ] ]
				ifNil: [
					allowPartialOpcodeTable ifFalse: [
						self error: 'Canonical function @' , cfnName , ' (for grouped family ' , fam , ', opcodes ' , ops printString , ') not found' ] ] ].
		sortedOps do: [ :op |
			(groupedOps includes: op) ifFalse: [
				| entry cfnName slot cf |
				entry := opcodeTable at: op.
				cfnName := entry at: 1.
				slot := entry at: 2.
				cf := canonicalModule functionNamed: cfnName ifAbsent: [ nil ].
				cf
					ifNotNil: [
						| res entryLbl |
						res := self
							       lowerCaseHandlerTag: 'op' , op printString
							       function: cf
							       inTos: inTos
							       slotSpec: slot.
						entryLbl := res at: 1.
						handlerBlocks addAll: (res at: 2).
						switchCases add: { op + bias. entryLbl } ]
					ifNil: [
						allowPartialOpcodeTable ifFalse: [
							self error: 'Canonical function @' , cfnName , ' (for opcode ' , op printString , ') not found' ] ] ] ] ].

	switchCases sort: [ :a :b | (a at: 1) < (b at: 1) ].

	sharedBlocks := OrderedCollection new: 2500.
	coldBlocks := OrderedCollection new: 400.
	entryLines := OrderedCollection new: 32.
	LLVMPass1WasmRuntimeHelpers new
		compiler: self;
		emitSharedBlocksInto: sharedBlocks;
		emitColdBlocksInto: coldBlocks;
		emitEntryLinesInto: entryLines.

	dispatchLines := OrderedCollection new: switchCases size + 16.
	self emitMergeHeader: mDispatch into: dispatchLines.
	dispatchLines add: '  switch i32 %bc, label %dispatch_default ['.
	switchCases do: [ :pair |
		dispatchLines add:
			'    i32 ' , (pair at: 1) printString , ', label %' , (pair at: 2) ].
	dispatchLines add: '  ]'.

	moduleOut := OrderedCollection new:
		             handlerBlocks size + sharedBlocks size + coldBlocks size + dispatchLines size + 64.
	LLVMPass1WasmRuntimeHelpers new
		compiler: self;
		assembleModuleHeaderInto: moduleOut;
		appendFunctionWithEntry: entryLines
			dispatch: dispatchLines
			handlers: handlerBlocks
			shared: sharedBlocks
			cold: coldBlocks
			into: moduleOut.
	^ String lf join: moduleOut
]

{ #category : 'dispatch helpers' }
LLVMPass1WasmCompiler >> emitFetchDispatchFrom: fromLbl ip: ipV sp: spV fpb: fpbV tos: tosV method: mV outTos: outTos tg: aTg into: out [

	| bc8 bc32 bcK bcS1 |
	bc8 := self
		       addrLdType: 'i8'
		       from: ipV
		       offset: 0
		       align: 1
		       tg: aTg
		       into: out.
	bc32 := aTg next: 'nbc'.
	bcK := aTg next: 'nbck'.
	out add: '  ' , bc32 , ' = zext i8 ' , bc8 , ' to i32'.
	outTos = 1
		ifTrue: [
			bcS1 := aTg next: 'nbcs1'.
			out add: '  ' , bcS1 , ' = add nuw nsw i32 ' , bc32 , ', 256'.
			out add: '  ' , bcK , ' = call i32 asm "", "=r,0"(i32 ' , bcS1 , ')'.
			self
				branchMerge: mDispatch
				from: fromLbl
				values: { ipV. spV. fpbV. tosV. mV. bcK }
				into: out ]
		ifFalse: [
			out add: '  ' , bcK , ' = call i32 asm "", "=r,0"(i32 ' , bc32 , ')'.
			self
				branchMerge: mDispatch
				from: fromLbl
				values: { ipV. spV. fpbV. tosV. mV. bcK }
				into: out ]
]

{ #category : 'vm helpers' }
LLVMPass1WasmCompiler >> emitLoadVmAddrOffset: off dst: dstOrNil tg: aTg into: out [

	| p r |
	p := aTg next: 'vmp'.
	r := dstOrNil ifNil: [ aTg next: 'vma' ].
	out add: '  ' , p , ' = getelementptr inbounds i8, ptr %vm, i64 ' , off printString.
	address32
		ifTrue: [ out add: '  ' , r , ' = load i32, ptr ' , p , ', align 4' ]
		ifFalse: [ out add: '  ' , r , ' = load ptr, ptr ' , p , ', align 8' ].
	^ r
]

{ #category : 'vm helpers' }
LLVMPass1WasmCompiler >> emitLoadVmAddrOffset: off tg: aTg into: out [

	^ self
		  emitLoadVmAddrOffset: off
		  dst: nil
		  tg: aTg
		  into: out
]

{ #category : 'vm helpers' }
LLVMPass1WasmCompiler >> emitLoadVmType: ty offset: off dst: dstOrNil tg: aTg into: out [

	^ aTg
		  emitLoadVmFieldType: ty
		  offset: off
		  dst: dstOrNil
		  into: out
]

{ #category : 'vm helpers' }
LLVMPass1WasmCompiler >> emitLoadVmType: ty offset: off tg: aTg into: out [

	^ aTg
		  emitLoadVmFieldType: ty
		  offset: off
		  dst: nil
		  into: out
]

{ #category : 'merge targets' }
LLVMPass1WasmCompiler >> emitMergeHeader: aMergeTarget into: outLines [

	| edges params |
	edges := aMergeTarget at: 3.
	edges isEmpty ifTrue: [ ^ false ].
	outLines add: (aMergeTarget at: 1) , ':'.
	params := aMergeTarget at: 2.
	1 to: params size do: [ :idx |
		| param var ty pairs |
		param := params at: idx.
		var := param at: 1.
		ty := param at: 2.
		pairs := ', ' join: (edges collect: [ :edge |
				          '[ ' , ((edge at: 2) at: idx) , ', %' , (edge at: 1) , ' ]' ]).
		outLines add: '  %' , var , ' = phi ' , ty , ' ' , pairs ].
	^ true
]

{ #category : 'dispatch helpers' }
LLVMPass1WasmCompiler >> emitReloadAndDispatchFrom: fromLbl outTos: outTos tg: aTg into: out [

	| nip nsp nfp nfpb nm ntos |
	nip := self emitLoadVmAddrOffset: LLVMHotStateOffsets offOutIp tg: aTg into: out.
	nsp := self emitLoadVmAddrOffset: LLVMHotStateOffsets offOutSp tg: aTg into: out.
	nfp := self emitLoadVmAddrOffset: LLVMHotStateOffsets offOutFp tg: aTg into: out.
	nfpb := self
		        addrAddConst: nfp
		        delta: self fpBias negated
		        tg: aTg
		        into: out.
	nm := self
		      emitLoadVmType: 'i64'
		      offset: LLVMHotStateOffsets offOutMethod
		      tg: aTg
		      into: out.
	outTos = 1
		ifTrue: [
			ntos := self
				        emitLoadVmType: 'i64'
				        offset: LLVMHotStateOffsets offOutTos
				        tg: aTg
				        into: out.
			self
				emitFetchDispatchFrom: fromLbl
				ip: nip
				sp: nsp
				fpb: nfpb
				tos: ntos
				method: nm
				outTos: 1
				tg: aTg
				into: out ]
		ifFalse: [
			self
				emitFetchDispatchFrom: fromLbl
				ip: nip
				sp: nsp
				fpb: nfpb
				tos: '0'
				method: nm
				outTos: 0
				tg: aTg
				into: out ]
]

{ #category : 'constants' }
LLVMPass1WasmCompiler >> fpBias [

	^ 128
]

{ #category : 'initialization' }
LLVMPass1WasmCompiler >> initialize [

	super initialize.
	address32 := false.
	withAOT := false.
	allowPartialOpcodeTable := false.
	targetDatalayout := self class wasm64Datalayout.
	targetTriple := self class wasm64Triple
]

{ #category : 'initialization' }
LLVMPass1WasmCompiler >> initializeCompilerState [

	tgTop := LLVMTempNameGenerator prefix: 'w_'.
	aty := address32
		       ifTrue: [ 'i32' ]
		       ifFalse: [ 'ptr' ].
	nullAddr := address32
		            ifTrue: [ '0' ]
		            ifFalse: [ 'null' ].

	mDispatch := self newMergeTargetNamed: 'dispatch' params: {
			             { 'ip'. aty }.
			             { 'sp'. aty }.
			             { 'fpb'. aty }.
			             #( 'tos' 'i64' ).
			             #( 'method' 'i64' ).
			             #( 'bc' 'i32' ) }.
	mCmpTrue := self newMergeTargetNamed: 'hot_cmp_true' params: {
			            { 'ct_ip'. aty }.
			            { 'ct_sp'. aty }.
			            { 'ct_fpb'. aty }.
			            #( 'ct_m' 'i64' ).
			            #( 'ct_tos' 'i64' ) }.
	mCmpFalse := self newMergeTargetNamed: 'hot_cmp_false' params: {
			             { 'cf_ip'. aty }.
			             { 'cf_sp'. aty }.
			             { 'cf_fpb'. aty }.
			             #( 'cf_m' 'i64' ).
			             #( 'cf_tos' 'i64' ) }.
	mRetMethod := self newMergeTargetNamed: 'hot_ret_method' params: {
			              { 'rm_ip'. aty }.
			              { 'rm_sp'. aty }.
			              { 'rm_fpb'. aty }.
			              #( 'rm_m' 'i64' ).
			              #( 'rm_val' 'i64' ).
			              #( 'rm_htos' 'i1' ).
			              #( 'rm_tos' 'i64' ) }.
	mRetBlock := self newMergeTargetNamed: 'hot_ret_block' params: {
			             { 'rb_ip'. aty }.
			             { 'rb_sp'. aty }.
			             { 'rb_fpb'. aty }.
			             #( 'rb_m' 'i64' ).
			             #( 'rb_val' 'i64' ).
			             #( 'rb_htos' 'i1' ).
			             #( 'rb_tos' 'i64' ) }.
	mSend := self newMergeTargetNamed: 'hot_send' params: {
			         { 'sd_ip'. aty }.
			         { 'sd_sp'. aty }.
			         { 'sd_fpb'. aty }.
			         #( 'sd_m' 'i64' ).
			         #( 'sd_sel' 'i64' ).
			         #( 'sd_nargs' 'i32' ) }.
	mSendTag := self newMergeTargetNamed: 'hot_send_tag' params: {
			            { 'st_ip'. aty }.
			            { 'st_sp'. aty }.
			            { 'st_fpb'. aty }.
			            #( 'st_m' 'i64' ).
			            #( 'st_sel' 'i64' ).
			            #( 'st_nargs' 'i32' ).
			            #( 'st_rcvr' 'i64' ).
			            #( 'st_tag' 'i32' ) }.
	mClosure := self newMergeTargetNamed: 'hot_closure' params: {
			            { 'cl_ip'. aty }.
			            { 'cl_sp'. aty }.
			            { 'cl_fpb'. aty }.
			            #( 'cl_m' 'i64' ).
			            #( 'cl_nargs' 'i32' ).
			            #( 'cl_rcvr' 'i64' ).
			            { 'cl_mc'. aty } }.

	mColdGenS1 := self newMergeTargetNamed: 'cold_generic_s1' params: {
			              { 'gs1_ip'. aty }.
			              { 'gs1_sp'. aty }.
			              { 'gs1_fpb'. aty }.
			              #( 'gs1_m' 'i64' ).
			              #( 'gs1_tos' 'i64' ) }.
	mColdGenS0 := self newMergeTargetNamed: 'cold_generic_s0' params: {
			              { 'gs0_ip'. aty }.
			              { 'gs0_sp'. aty }.
			              { 'gs0_fpb'. aty }.
			              #( 'gs0_m' 'i64' ) }.
	mColdArithS1 := self newMergeTargetNamed: 'cold_arith_s1' params: {
			                { 'as1_ip'. aty }.
			                { 'as1_sp'. aty }.
			                { 'as1_fpb'. aty }.
			                #( 'as1_m' 'i64' ).
			                #( 'as1_tos' 'i64' ) }.
	mColdArithS0 := self newMergeTargetNamed: 'cold_arith_s0' params: {
			                { 'as0_ip'. aty }.
			                { 'as0_sp'. aty }.
			                { 'as0_fpb'. aty }.
			                #( 'as0_m' 'i64' ) }.
	mColdFbox := self newMergeTargetNamed: 'cold_float_box' params: {
			             { 'fb_ip'. aty }.
			             { 'fb_sp'. aty }.
			             { 'fb_fpb'. aty }.
			             #( 'fb_m' 'i64' ).
			             #( 'fb_val' 'double' ) }.
	mColdMarryTc := self newMergeTargetNamed: 'cold_marry_tc' params: {
			                { 'mt_ip'. aty }.
			                { 'mt_sp'. aty }.
			                { 'mt_fpb'. aty }.
			                #( 'mt_m' 'i64' ) }.
	mColdMarryCl := self newMergeTargetNamed: 'cold_marry_cl' params: {
			                { 'mc_ip'. aty }.
			                { 'mc_sp'. aty }.
			                { 'mc_fpb'. aty }.
			                #( 'mc_m' 'i64' ).
			                #( 'mc_nc' 'i32' ) }.
	mColdCtxIvar := self newMergeTargetNamed: 'cold_ctx_ivar' params: {
			                { 'ci_ip'. aty }.
			                { 'ci_sp'. aty }.
			                { 'ci_fpb'. aty }.
			                #( 'ci_m' 'i64' ).
			                #( 'ci_idx' 'i32' ) }.
	mColdOverflow := self newMergeTargetNamed: 'cold_overflow' params: {
			                 { 'ov_ip'. aty }.
			                 { 'ov_sp'. aty }.
			                 { 'ov_fpb'. aty }.
			                 #( 'ov_m' 'i64' ) }.
	mColdEvents := self newMergeTargetNamed: 'cold_events' params: {
			               { 'ev_ip'. aty }.
			               { 'ev_sp'. aty }.
			               { 'ev_fpb'. aty }.
			               #( 'ev_m' 'i64' ) }.
	mColdAotEnter := self newMergeTargetNamed: 'cold_aot_enter' params: #(
			                 #( 'ae_fn' 'ptr' )
			                 #( 'ae_sp' 'ptr' )
			                 #( 'ae_fp' 'ptr' )
			                 #( 'ae_m' 'i64' )
			                 #( 'ae_dpc' 'i32' )
			                 #( 'ae_mc' 'ptr' ) ).
	mColdReturn := self newMergeTargetNamed: 'cold_return' params: {
			               { 'cr_ip'. aty }.
			               { 'cr_sp'. aty }.
			               { 'cr_fpb'. aty }.
			               #( 'cr_m' 'i64' ).
			               #( 'cr_val' 'i64' ).
			               #( 'cr_is_caller' 'i32' ) }.
	mColdSendMiss := self newMergeTargetNamed: 'cold_send_miss' params: {
			                 { 'sm_ip'. aty }.
			                 { 'sm_sp'. aty }.
			                 { 'sm_fpb'. aty }.
			                 #( 'sm_m' 'i64' ).
			                 #( 'sm_sel' 'i64' ).
			                 #( 'sm_tag' 'i32' ).
			                 #( 'sm_nargs' 'i32' ) }.
	mColdCallPrim := self newMergeTargetNamed: 'cold_call_prim' params: {
			                 { 'cp_ip'. aty }.
			                 { 'cp_sp'. aty }.
			                 { 'cp_fpb'. aty }.
			                 #( 'cp_m' 'i64' ).
			                 { 'cp_mc'. aty }.
			                 #( 'cp_nargs' 'i32' ) }.
	mColdExecMethod := self newMergeTargetNamed: 'cold_exec_method' params: {
			                   { 'em_ip'. aty }.
			                   { 'em_sp'. aty }.
			                   { 'em_fpb'. aty }.
			                   #( 'em_m' 'i64' ).
			                   { 'em_mc'. aty }.
			                   #( 'em_nargs' 'i32' ) }
]

{ #category : 'lowering' }
LLVMPass1WasmCompiler >> lowerCaseHandlerTag: tagString function: aCanonicalFunction inTos: inTosInteger slotSpec: slotSpec [

	^ LLVMPass1WasmHandlerLowerer new
		  compiler: self;
		  profMap: canonicalModule profMap;
		  tag: tagString;
		  canonicalFunction: aCanonicalFunction;
		  inTos: inTosInteger;
		  slotSpec: slotSpec;
		  lower
]

{ #category : 'accessing - merge targets' }
LLVMPass1WasmCompiler >> mClosure [ ^ mClosure ]

{ #category : 'accessing - merge targets' }
LLVMPass1WasmCompiler >> mCmpFalse [ ^ mCmpFalse ]

{ #category : 'accessing - merge targets' }
LLVMPass1WasmCompiler >> mCmpTrue [ ^ mCmpTrue ]

{ #category : 'accessing - merge targets' }
LLVMPass1WasmCompiler >> mColdAotEnter [ ^ mColdAotEnter ]

{ #category : 'accessing - merge targets' }
LLVMPass1WasmCompiler >> mColdArithS0 [ ^ mColdArithS0 ]

{ #category : 'accessing - merge targets' }
LLVMPass1WasmCompiler >> mColdArithS1 [ ^ mColdArithS1 ]

{ #category : 'accessing - merge targets' }
LLVMPass1WasmCompiler >> mColdCallPrim [ ^ mColdCallPrim ]

{ #category : 'accessing - merge targets' }
LLVMPass1WasmCompiler >> mColdCtxIvar [ ^ mColdCtxIvar ]

{ #category : 'accessing - merge targets' }
LLVMPass1WasmCompiler >> mColdEvents [ ^ mColdEvents ]

{ #category : 'accessing - merge targets' }
LLVMPass1WasmCompiler >> mColdExecMethod [ ^ mColdExecMethod ]

{ #category : 'accessing - merge targets' }
LLVMPass1WasmCompiler >> mColdFbox [ ^ mColdFbox ]

{ #category : 'accessing - merge targets' }
LLVMPass1WasmCompiler >> mColdGenS0 [ ^ mColdGenS0 ]

{ #category : 'accessing - merge targets' }
LLVMPass1WasmCompiler >> mColdGenS1 [ ^ mColdGenS1 ]

{ #category : 'accessing - merge targets' }
LLVMPass1WasmCompiler >> mColdMarryCl [ ^ mColdMarryCl ]

{ #category : 'accessing - merge targets' }
LLVMPass1WasmCompiler >> mColdMarryTc [ ^ mColdMarryTc ]

{ #category : 'accessing - merge targets' }
LLVMPass1WasmCompiler >> mColdOverflow [ ^ mColdOverflow ]

{ #category : 'accessing - merge targets' }
LLVMPass1WasmCompiler >> mColdReturn [ ^ mColdReturn ]

{ #category : 'accessing - merge targets' }
LLVMPass1WasmCompiler >> mColdSendMiss [ ^ mColdSendMiss ]

{ #category : 'accessing - merge targets' }
LLVMPass1WasmCompiler >> mDispatch [ ^ mDispatch ]

{ #category : 'accessing - merge targets' }
LLVMPass1WasmCompiler >> mRetBlock [ ^ mRetBlock ]

{ #category : 'accessing - merge targets' }
LLVMPass1WasmCompiler >> mRetMethod [ ^ mRetMethod ]

{ #category : 'accessing - merge targets' }
LLVMPass1WasmCompiler >> mSend [ ^ mSend ]

{ #category : 'accessing - merge targets' }
LLVMPass1WasmCompiler >> mSendTag [ ^ mSendTag ]

{ #category : 'merge targets' }
LLVMPass1WasmCompiler >> newMergeTargetNamed: nameString params: paramsArray [

	^ {
		  nameString.
		  paramsArray.
		  OrderedCollection new }
]

{ #category : 'accessing' }
LLVMPass1WasmCompiler >> nullAddr [

	^ nullAddr
]

{ #category : 'address helpers' }
LLVMPass1WasmCompiler >> oopToAddr: oop tg: aTg into: out [
	"Convert an i64 Spur64 oop into hot address type ATY."

	| a p |
	address32
		ifTrue: [
			a := aTg next: 'oa'.
			out add: '  ' , a , ' = trunc i64 ' , oop , ' to i32'.
			^ a ]
		ifFalse: [
			p := aTg next: 'op'.
			out add: '  ' , p , ' = inttoptr i64 ' , oop , ' to ptr'.
			^ p ]
]

{ #category : 'merge targets' }
LLVMPass1WasmCompiler >> prependMergeEdge: aMergeTarget from: fromLbl values: valuesArray [

	| params |
	params := aMergeTarget at: 2.
	valuesArray size = params size ifFalse: [
		self error:
			'MergeTarget ' , (aMergeTarget at: 1) , ': expected ' , params size printString
			, ' vals, got ' , valuesArray size printString ].
	(aMergeTarget at: 3) addFirst: { fromLbl. valuesArray }
]

{ #category : 'address helpers' }
LLVMPass1WasmCompiler >> ptrToAddr: p tg: aTg into: out [
	"Convert a ptr (e.g. loaded from C struct) into hot address type ATY."

	| pi a |
	address32 ifTrue: [
		pi := aTg next: 'pi'.
		a := aTg next: 'a32'.
		out add: '  ' , pi , ' = ptrtoint ptr ' , p , ' to i64'.
		out add: '  ' , a , ' = trunc i64 ' , pi , ' to i32'.
		^ a ].
	^ p
]

{ #category : 'accessing' }
LLVMPass1WasmCompiler >> targetDatalayout [

	^ targetDatalayout
]

{ #category : 'accessing' }
LLVMPass1WasmCompiler >> targetDatalayout: aString [

	targetDatalayout := aString
]

{ #category : 'accessing' }
LLVMPass1WasmCompiler >> targetTriple [

	^ targetTriple
]

{ #category : 'accessing' }
LLVMPass1WasmCompiler >> targetTriple: aString [

	targetTriple := aString
]

{ #category : 'accessing' }
LLVMPass1WasmCompiler >> tgTop [

	^ tgTop
]

{ #category : 'accessing' }
LLVMPass1WasmCompiler >> withAOT [

	^ withAOT
]

{ #category : 'accessing' }
LLVMPass1WasmCompiler >> withAOT: aBoolean [

	withAOT := aBoolean
]
