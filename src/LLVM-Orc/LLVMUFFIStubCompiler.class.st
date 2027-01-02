"
I compile eligible Pharo `UnifiedFFI` same-thread callout methods (`TFSameThreadRunner` + non-variadic `TFFunctionDefinition`) directly into verified `!llvmir.orc.uffi` LLVM 23 IR trampolines for `LLVMOrcEngine`.

Key properties:
- Zero changes to `UnifiedFFI`, `Cairo`, `Pango`, `ModernMorphic`, `Poppler`, `SQLite`, `Zstd`, `TreeSitter`, `LibUV`, or `LibC`.
- Exact SistaV1 bytecode verification: proves the generated `ffiCall:` method performs only standard scalar/pointer marshalling and standard return conversion (never skipping out-parameter unpacking, string encoding/freeing, struct wrappers, or `autoRelease`).
- ASLR- & `.orcobj` disk-cache-safe: loads the resolved C function pointer dynamically from `method_oop`'s `TFExternalFunction` literal handle (verifying `TFExternalFunction` classIndex, permanent 22-bit Spur `identityHash`, and validated CIF handle, bailing cleanly at `pc = 0` on the very first unvalidated call so `TFExternalFunction>>#validate` runs `dlsym` once).
- Zero intermediate allocations: unboxes `SmallInteger`, `Character`, `Boolean`, `SmallFloat64`, `BoxedFloat64`, `ExternalAddress`, `nil`, `FFIExternalObject` handles, and already-pinned raw-bits buffers (`ByteArray`, `Float32Array`, `WordArray`, `IntegerArray`, `Bitmap`, `ByteString`, `DoubleByteArray`, `DoubleWordArray`) directly into C-ABI registers (`signext`/`zeroext`-accurate across `x86-64`, `AArch64` AAPCS64, and `arm64-apple-darwin`).
- Callback & GC safe: syncs interpreter frame state (`llvmir_ffi_enter`) before the C call and verifies post-call frame integrity (`llvmir_ffi_after_call_ok` / `llvmir_ffi_complete_return`) without ever bailing to `pc = 0` after the C call has executed.
"
Class {
	#name : 'LLVMUFFIStubCompiler',
	#superclass : 'Object',
	#instVars : [
		'targetLayout',
		'targetTriple',
		'speculativeEpoch',
		'forceBailSupport',
		'module',
		'function',
		'builder',
		'vmArg',
		'spArg',
		'fpArg',
		'methodArg',
		'dpcArg',
		'vmNil',
		'bailPc0Block',
		'bcStart'
	],
	#category : 'LLVM-Orc',
	#package : 'LLVM-Orc'
}

{ #category : 'testing' }
LLVMUFFIStubCompiler class >> analyzeMethod: aCompiledMethod [

	^ self new analyzeMethod: aCompiledMethod
]

{ #category : 'testing' }
LLVMUFFIStubCompiler class >> canCompileMethod: aCompiledMethod [

	^ (self new analyzeMethod: aCompiledMethod) notNil
]

{ #category : 'compiling' }
LLVMUFFIStubCompiler class >> compileMethod: aCompiledMethod layout: aLayout triple: aTripleString speculativeEpoch: anEpochInteger forceBailSupport: forceBailBool [

	^ self new
		  targetLayout: aLayout;
		  targetTriple: aTripleString;
		  speculativeEpoch: anEpochInteger;
		  forceBailSupport: forceBailBool;
		  compileMethod: aCompiledMethod
]

{ #category : 'analysis' }
LLVMUFFIStubCompiler >> analyzeMethod: aCompiledMethod [

	| headerOop start end bytecodes decoder insns pos n runner ef efLitIdx def abi paramTypes retType paramSpecs consIns sendSel retMode |
	(aCompiledMethod notNil and: [ aCompiledMethod isCompiledMethod ]) ifFalse: [ ^ nil ].
	aCompiledMethod primitive = 0 ifFalse: [ ^ nil ].
	(aCompiledMethod basicSize - aCompiledMethod endPC) = 5 ifFalse: [ ^ nil ].
	headerOop := LLVMAOTFrameModel headerOopForMethod: aCompiledMethod.
	((headerOop bitShift: -63) = 1 and: [
		 (headerOop bitAnd: 7) = 1 and: [ (headerOop bitAnd: 16r80000) = 0 ] ])
		ifFalse: [ ^ nil ].
	start := aCompiledMethod initialPC.
	end := aCompiledMethod endPC.
	(end >= start and: [ end - start + 1 <= 512 ]) ifFalse: [ ^ nil ].
	bytecodes := ByteArray new: end - start + 1.
	start to: end do: [ :i | bytecodes at: i - start + 1 put: (aCompiledMethod at: i) ].
	decoder := [ LLVMSistaDecoder decodeBytecodes: bytecodes ]
		           on: Error
		           do: [ :ignore | ^ nil ].
	(decoder usesClosures or: [
		 decoder usesThisContext or: [
			 decoder usesSuperSend or: [ decoder usesRemoteTemps ] ] ]) ifTrue: [ ^ nil ].
	insns := decoder instructions.
	n := insns size.
	n < 5 ifTrue: [ ^ nil ].

	"1. First instruction: pushConstant: TFSameThreadRunner"
	runner := self constantValueOf: (insns at: 1) in: aCompiledMethod ifNone: [ ^ nil ].
	(runner notNil and: [ runner class name == #TFSameThreadRunner ]) ifFalse: [ ^ nil ].

	"2. Second instruction: pushConstant: TFExternalFunction"
	ef := self constantValueOf: (insns at: 2) in: aCompiledMethod ifNone: [ ^ nil ].
	(ef notNil and: [ ef class name == #TFExternalFunction ]) ifFalse: [ ^ nil ].
	efLitIdx := self literalIndexOfIdentical: ef in: aCompiledMethod.
	efLitIdx ifNil: [ ^ nil ].
	def := [ ef instVarNamed: #definition ] on: Error do: [ :ignore | ^ nil ].
	(def notNil and: [ def class name == #TFFunctionDefinition ]) ifFalse: [ ^ nil ].
	abi := [ def instVarNamed: #abi ] on: Error do: [ :ignore | ^ nil ].
	(abi isNil or: [ abi = 0 ]) ifFalse: [ ^ nil ].
	paramTypes := [ def instVarNamed: #parameterTypes ] on: Error do: [ :ignore | ^ nil ].
	retType := [ def instVarNamed: #returnType ] on: Error do: [ :ignore | ^ nil ].
	(paramTypes isSequenceable and: [ paramTypes size <= 16 and: [ retType notNil ] ])
		ifFalse: [ ^ nil ].

	"3. Match exact parameter push + marshalling instructions"
	pos := 3.
	paramSpecs := OrderedCollection new: paramTypes size.
	1 to: paramTypes size do: [ :pIdx |
		| cType srcPair srcSpec marshallPair sendKind nextPos |
		pos > n ifTrue: [ ^ nil ].
		cType := self resolveCTypeDescriptor: (paramTypes at: pIdx) forReturn: false.
		cType ifNil: [ ^ nil ].
		srcPair := self parseValueSourceAt: pos in: insns method: aCompiledMethod.
		srcPair ifNil: [ ^ nil ].
		srcSpec := srcPair first.
		pos := srcPair second.
		marshallPair := self
			                parseParamMarshallAt: pos
			                in: insns
			                method: aCompiledMethod
			                cType: cType
			                source: srcSpec.
		marshallPair ifNil: [ ^ nil ].
		sendKind := marshallPair first.
		nextPos := marshallPair second.
		pos := nextPos.
		paramSpecs add: (Dictionary new
				 at: #source put: srcSpec;
				 at: #cType put: cType;
				 at: #marshall put: sendKind;
				 yourself) ].

	"4. Match pushConsArray: K -> [storeIntoTemp:] -> send: #invokeFunction:withArguments:"
	pos > n ifTrue: [ ^ nil ].
	consIns := insns at: pos.
	(consIns opcode = 231 and: [
		 consIns pushNewArrayPopValues and: [
			 consIns pushNewArrayCount = paramTypes size ] ]) ifFalse: [ ^ nil ].
	pos := pos + 1.
	(pos <= n and: [ (insns at: pos) opcode = 245 ]) ifTrue: [ pos := pos + 1 ].
	pos > n ifTrue: [ ^ nil ].
	sendSel := self literalSendSelectorOf: (insns at: pos) in: aCompiledMethod numArgs: 2.
	sendSel == #invokeFunction:withArguments: ifFalse: [ ^ nil ].
	pos := pos + 1.

	"5. Match exact return conversion tail through final bytecode"
	retType := self resolveCTypeDescriptor: retType forReturn: true.
	retType ifNil: [ ^ nil ].
	retMode := self
		           parseReturnTailFrom: pos
		           in: insns
		           method: aCompiledMethod
		           returnCType: retType.
	retMode ifNil: [ ^ nil ].

	^ Dictionary new
		  at: #method put: aCompiledMethod;
		  at: #headerOop put: headerOop;
		  at: #bytecodes put: bytecodes;
		  at: #ef put: ef;
		  at: #efLitIdx put: efLitIdx;
		  at: #params put: paramSpecs asArray;
		  at: #returnCType put: retType;
		  at: #returnMode put: retMode;
		  at: #lastPc put: insns last pc;
		  yourself
]

{ #category : 'private - abi' }
LLVMUFFIStubCompiler >> cAbiAttrForCType: cTypeDict [

	| bits |
	self usesNarrowIntExtendAttrs ifFalse: [ ^ '' ].
	bits := cTypeDict at: #bits.
	(bits = 8 or: [ bits = 16 ]) ifFalse: [ ^ '' ].
	^ (cTypeDict at: #signed)
		  ifTrue: [ 'signext' ]
		  ifFalse: [ 'zeroext' ]
]

{ #category : 'private - class indices' }
LLVMUFFIStubCompiler >> classIndexOfGlobalNamed: aSymbol [

	| cls h |
	cls := Smalltalk globals at: aSymbol ifAbsent: [ ^ 0 ].
	cls isBehavior ifFalse: [ ^ 0 ].
	h := [ cls basicIdentityHash ] on: Error do: [ :ignore | ^ 0 ].
	^ (h isInteger and: [ h > 8 and: [ h <= 16r3FFFFF ] ])
		  ifTrue: [ h ]
		  ifFalse: [ 0 ]
]

{ #category : 'compiling' }
LLVMUFFIStubCompiler >> compileMethod: aCompiledMethod [

	| spec layout triple headerOop headerOopHex bytecodes fnv1a64 fnv1a64Hex fnName entryBlock checkSpBlock checkEfBlock callBlock retFastBlock retSlowBlock osrTag isNotOsr limPtr spMinus limVal spOk cFnPtr unboxedArgs cRes boxedRes afterOk okCond retIp |
	spec := self analyzeMethod: aCompiledMethod.
	spec ifNil: [
		LLVMOrcUnsupportedMethod
			signalFor: aCompiledMethod
			reason: 'Method is not an eligible same-thread UnifiedFFI callout' ].
	layout := targetLayout ifNil: [ LLVMTargetLayout defaultOffline ].
	triple := (targetTriple notNil and: [ targetTriple isEmpty not ])
		          ifTrue: [ targetTriple ]
		          ifFalse: [ 'x86_64-unknown-linux-gnu' ].

	headerOop := spec at: #headerOop.
	headerOopHex := LLVMAOTRuntimeABI hex64: headerOop.
	bytecodes := spec at: #bytecodes.
	bcStart := LLVMAOTFrameModel bcStartForHeaderOop: headerOop.
	fnv1a64 := LLVMAOTRuntimeABI fnv1a64ForHeaderOop: headerOop bytecodes: bytecodes.
	fnv1a64Hex := LLVMAOTRuntimeABI hex64: fnv1a64.
	fnName := 'llvmir_uffi_' , (self sanitizeSymbolFragment: aCompiledMethod methodClass name asString)
	          , '_' , (self sanitizeSymbolFragment: aCompiledMethod selector asString)
	          , '_' , (fnv1a64Hex copyFrom: 1 to: 8).

	module := LLVMModule named: fnName.
	layout targetDataLayout ifNotNil: [ :dl | module targetDataLayout: dl ].
	module targetTriple: triple.
	module ensureSpur64TbaaTree.
	self declareRuntimeHelpersOn: module.

	function := module
		            defineFunction: fnName
		            returnType: LLVMType i64
		            paramTypes: {
				            LLVMType ptr.
				            LLVMType ptr.
				            LLVMType ptr.
				            LLVMType i64.
				            LLVMType i32 }
		            paramNames: #( 'vm' 'sp' 'fp' 'method' 'dpc' )
		            attributes: 'nounwind'.
	vmArg := function argumentAt: 1.
	spArg := function argumentAt: 2.
	fpArg := function argumentAt: 3.
	methodArg := function argumentAt: 4.
	dpcArg := function argumentAt: 5.

	builder := LLVMIRBuilder new.
	builder address32: layout address32.

	entryBlock := function appendBlock: 'entry'.
	checkSpBlock := function appendBlock: 'chk_sp'.
	checkEfBlock := function appendBlock: 'chk_ef'.
	bailPc0Block := function appendBlock: 'bail_pc0'.

	builder positionAtEnd: bailPc0Block.
	self emitBailoutAtPc0WithLayout: layout.

	builder positionAtEnd: entryBlock.
	vmNil := builder
		         loadInvariant: LLVMType i64
		         from: (builder gepI8: vmArg offset: layout offNilObj)
		         align: 8
		         tbaa: module tbaaVmHotStateId.
	osrTag := builder lshr: dpcArg by: (LLVMValue i32: 8).
	isNotOsr := builder icmp: #eq lhs: osrTag rhs: (LLVMValue i32: 0).
	forceBailSupport == true
		ifTrue: [
			| fbGlobal fbVal fbZero canEnter |
			fbGlobal := LLVMAOTRuntimeABI declareForceBailGlobalOn: module.
			fbVal := builder loadVolatile: LLVMType i32 from: fbGlobal align: 4.
			fbZero := builder icmp: #eq lhs: fbVal rhs: (LLVMValue i32: 0).
			canEnter := builder and: isNotOsr and: fbZero.
			builder condBrLikely: canEnter trueBlock: checkSpBlock falseBlock: bailPc0Block ]
		ifFalse: [
			builder condBrLikely: isNotOsr trueBlock: checkSpBlock falseBlock: bailPc0Block ].

	"Ensure StackPage headroom (including 16 bytes for callback newMethod push) before C call."
	builder positionAtEnd: checkSpBlock.
	limPtr := builder
		          load: LLVMType ptr
		          from: (builder gepI8: vmArg offset: layout offStackLimitPtr)
		          align: 8
		          tbaa: module tbaaVmHotStateId.
	limVal := builder load: LLVMType ptr from: limPtr align: 8.
	spMinus := builder gepI8: spArg offset: -16.
	spOk := builder
		        icmp: #uge
		        lhs: (builder ptrToInt: spMinus type: LLVMType i64)
		        rhs: (builder ptrToInt: limVal type: LLVMType i64).
	builder condBrLikely: spOk trueBlock: checkEfBlock falseBlock: bailPc0Block.

	"Load & verify TFExternalFunction handle + TFFunctionDefinition CIF handle dynamically."
	builder positionAtEnd: checkEfBlock.
	cFnPtr := self
		          emitLoadValidatedFunctionPointerFromSpec: spec
		          FailureBlock: bailPc0Block.

	"Unbox all arguments (any out-of-range, coerced, or unpinned object branches to bail_pc0 BEFORE C call)."
	unboxedArgs := (spec at: #params) collectWithIndex: [ :pSpec :idx |
		               self
			               emitUnboxParameter: pSpec
			               index: idx
			               numMethodArgs: aCompiledMethod numArgs ].

	callBlock := function appendBlock: 'do_ffi_call'.
	builder br: callBlock.
	builder positionAtEnd: callBlock.

	retIp := builder
		         gepI8: (builder intToPtr: methodArg type: LLVMType ptr)
		         offset: bcStart + (spec at: #lastPc).
	builder
		call: 'llvmir_ffi_enter'
		returnType: LLVMType void
		args: { fpArg. spArg. retIp. methodArg }.

	cRes := self
		        emitIndirectCCallTo: cFnPtr
		        args: unboxedArgs
		        paramSpecs: (spec at: #params)
		        returnCType: (spec at: #returnCType).

	boxedRes := self
		            emitBoxReturnValue: cRes
		            returnCType: (spec at: #returnCType)
		            returnMode: (spec at: #returnMode).

	afterOk := builder
		           call: 'llvmir_ffi_after_call_ok'
		           returnType: LLVMType i32
		           args: { fpArg. spArg }
		           name: 'ffi_ok'.
	okCond := builder icmp: #ne lhs: afterOk rhs: (LLVMValue i32: 0).
	retFastBlock := function appendBlock: 'ret_fast'.
	retSlowBlock := function appendBlock: 'ret_slow'.
	builder condBrLikely: okCond trueBlock: retFastBlock falseBlock: retSlowBlock.

	builder positionAtEnd: retFastBlock.
	builder ret: boxedRes.

	builder positionAtEnd: retSlowBlock.
	builder
		call: 'llvmir_ffi_complete_return'
		returnType: LLVMType void
		args: { vmArg. boxedRes }.
	builder ret: (LLVMValue i64: layout aotBailoutSentinel).

	module
		addAotEntryNamed: fnName
		headerOopHex: headerOopHex
		fnv1a64Hex: fnv1a64Hex
		bcLen: bytecodes size.
	module
		addNamedMetadata: 'llvmir.orc.uffi'
		nodeIds: { (module addMetadataNode: '!{i32 1}') }.

	^ LLVMAOTCompiledArtifact new
		  method: aCompiledMethod;
		  module: module;
		  irString: module printIR;
		  functionName: fnName;
		  headerOop: headerOop;
		  headerOopHex: headerOopHex;
		  fnv1a64: fnv1a64;
		  fnv1a64Hex: fnv1a64Hex;
		  bytecodeSize: bytecodes size;
		  flags: 44;
		  osrPCs: #(  );
		  reachablePCs: #( 0 );
		  usedSpeculation: false;
		  speculativeEpoch: nil;
		  isUffiStub: true;
		  yourself
]

{ #category : 'private - decoding' }
LLVMUFFIStubCompiler >> constantValueOf: anIns in: aCompiledMethod ifNone: aBlock [

	| op |
	op := anIns opcode.
	((op between: 32 and: 63) or: [ op = 228 ]) ifTrue: [
		^ aCompiledMethod literalAt: anIns literalIndex + 1 ].
	op = 77 ifTrue: [ ^ true ].
	op = 78 ifTrue: [ ^ false ].
	op = 79 ifTrue: [ ^ nil ].
	op = 80 ifTrue: [ ^ 0 ].
	op = 81 ifTrue: [ ^ 1 ].
	op = 232 ifTrue: [
		^ anIns operand + (anIns hasExtB
			   ifTrue: [ anIns extB bitShift: 8 ]
			   ifFalse: [ 0 ]) ].
	op = 233 ifTrue: [
		^ Character value: (anIns operand + (anIns hasExtA
				    ifTrue: [ anIns extA bitShift: 8 ]
				    ifFalse: [ 0 ])) ].
	^ aBlock value
]

{ #category : 'private - declarations' }
LLVMUFFIStubCompiler >> declareRuntimeHelpersOn: aModule [

	aModule
		declareFunction: 'llvmir_ffi_enter'
		returnType: LLVMType void
		paramTypes: { LLVMType ptr. LLVMType ptr. LLVMType ptr. LLVMType i64 }.
	aModule
		declareFunction: 'llvmir_ffi_after_call_ok'
		returnType: LLVMType i32
		paramTypes: { LLVMType ptr. LLVMType ptr }.
	aModule
		declareFunction: 'llvmir_ffi_complete_return'
		returnType: LLVMType void
		paramTypes: { LLVMType ptr. LLVMType i64 }.
	aModule
		declareFunction: 'llvmir_ffi_current_receiver'
		returnType: LLVMType i64
		paramTypes: #(  ).
	aModule
		declareFunction: 'llvmir_ffi_box_pointer'
		returnType: LLVMType i64
		paramTypes: { LLVMType ptr }.
	aModule
		declareFunction: 'llvmir_ffi_box_double'
		returnType: LLVMType i64
		paramTypes: { LLVMType double }.
	aModule
		declareFunction: 'llvmir_ffi_box_i64'
		returnType: LLVMType i64
		paramTypes: { LLVMType i64 }.
	aModule
		declareFunction: 'llvmir_ffi_box_u64'
		returnType: LLVMType i64
		paramTypes: { LLVMType i64 }.
	aModule
		declareFunction: 'llvmir_ffi_follow_fwd'
		returnType: LLVMType i64
		paramTypes: { LLVMType i64 }.
	aModule
		declareFunction: 'llvmir_prim_true_obj'
		returnType: LLVMType i64
		paramTypes: #(  ).
	aModule
		declareFunction: 'llvmir_prim_false_obj'
		returnType: LLVMType i64
		paramTypes: #(  )
]

{ #category : 'private - class indices' }
LLVMUFFIStubCompiler >> directSlot0HandleClassIndices [
	"Return non-zero Spur64 classIndices of ExternalObject / FFIExternalReference / FFIExternalArray / FFICallback / FFIValueHolder / FFIExternalValueHolder hierarchies whose #tfPointerAddress unwraps slot 0 ('handle' or 'data') without pointer arithmetic."

	| out extObjMethod extArrMethod cbMethod vhMethod evhMethod defaultGetHandle vhGetHandle |
	out := OrderedCollection new.
	extObjMethod := Smalltalk globals
		                at: #ExternalObject
		                ifPresent: [ :c | c lookupSelector: #tfPointerAddress ]
		                ifAbsent: [ nil ].
	extArrMethod := Smalltalk globals
		                at: #FFIExternalArray
		                ifPresent: [ :c | c lookupSelector: #tfPointerAddress ]
		                ifAbsent: [ nil ].
	cbMethod := Smalltalk globals
		            at: #FFICallback
		            ifPresent: [ :c | c lookupSelector: #tfPointerAddress ]
		            ifAbsent: [ nil ].
	vhMethod := Smalltalk globals
		            at: #FFIValueHolder
		            ifPresent: [ :c | c lookupSelector: #tfPointerAddress ]
		            ifAbsent: [ nil ].
	evhMethod := Smalltalk globals
		             at: #FFIExternalValueHolder
		             ifPresent: [ :c | c lookupSelector: #tfPointerAddress ]
		             ifAbsent: [ nil ].
	defaultGetHandle := Smalltalk globals
		                    at: #ExternalObject
		                    ifPresent: [ :c | c lookupSelector: #getHandle ]
		                    ifAbsent: [ nil ].
	vhGetHandle := Smalltalk globals
		               at: #FFIValueHolder
		               ifPresent: [ :c | c lookupSelector: #getHandle ]
		               ifAbsent: [ nil ].
	#( #ExternalObject #FFIExternalObject #FFIExternalReference #FFIExternalArray #FFICallback #FFIValueHolder #FFIExternalValueHolder )
		do: [ :rootSym |
			Smalltalk globals at: rootSym ifPresent: [ :rootCls |
				rootCls withAllSubclassesDo: [ :cls |
					| ivars tfm ghm ci ok |
					ivars := cls allInstVarNames.
					tfm := cls lookupSelector: #tfPointerAddress.
					ghm := cls lookupSelector: #getHandle.
					ok := (ivars isNotEmpty and: [ ivars first == #handle ])
						      ifTrue: [
							      (tfm notNil and: [ tfm == extArrMethod ]) or: [
								      (tfm notNil and: [
									       tfm == extObjMethod or: [ tfm == cbMethod or: [ tfm == vhMethod ] ] ])
									      and: [
										      ghm == defaultGetHandle or: [
											      ghm == vhGetHandle or: [
												      ghm notNil and: [
													      ghm primitive = 264 "quick return ivar 0" ] ] ] ] ] ]
						      ifFalse: [
							      ivars isNotEmpty and: [
								      ivars first == #data and: [
									      tfm notNil and: [ tfm == evhMethod ] ] ] ].
					ok ifTrue: [
						ci := [ cls basicIdentityHash ] on: Error do: [ :ignore | 0 ].
						(ci isInteger and: [
							 ci > 8 and: [ ci <= 16r3FFFFF and: [ (out includes: ci) not ] ] ])
							ifTrue: [ out add: ci ] ] ] ] ].
	^ out asArray
]

{ #category : 'private - lowering' }
LLVMUFFIStubCompiler >> emitBailoutAtPc0WithLayout: layout [

	| tbaaVm mPtr ip0 |
	tbaaVm := module tbaaVmHotStateId.
	mPtr := builder intToPtr: methodArg type: LLVMType ptr.
	ip0 := builder gepI8: mPtr offset: bcStart.
	builder
		store: ip0
		to: (builder gepI8: vmArg offset: layout offOutIp)
		align: 8
		tbaa: tbaaVm.
	builder
		store: spArg
		to: (builder gepI8: vmArg offset: layout offOutSp)
		align: 8
		tbaa: tbaaVm.
	builder
		store: fpArg
		to: (builder gepI8: vmArg offset: layout offOutFp)
		align: 8
		tbaa: tbaaVm.
	builder
		store: methodArg
		to: (builder gepI8: vmArg offset: layout offOutMethod)
		align: 8
		tbaa: tbaaVm.
	builder
		store: (LLVMValue i64: 0)
		to: (builder gepI8: vmArg offset: layout offOutTos)
		align: 8
		tbaa: tbaaVm.
	builder ret: (LLVMValue i64: layout aotBailoutSentinel)
]

{ #category : 'private - lowering' }
LLVMUFFIStubCompiler >> emitBoxReturnValue: cRes returnCType: retCType returnMode: retMode [

	| kind bits signed i64Val shifted |
	retMode == #returnSelf ifTrue: [
		^ builder
			  call: 'llvmir_ffi_current_receiver'
			  returnType: LLVMType i64
			  args: #(  )
			  name: 'self_ret' ].

	kind := retCType at: #kind.
	retMode == #returnCharacter ifTrue: [
		| u64 |
		u64 := builder zext: cRes to: LLVMType i64.
		shifted := builder shl: u64 by: (LLVMValue i64: 3).
		^ builder or: shifted and: (LLVMValue i64: LLVMAOTFrameModel spurCharTag) ].

	retMode == #returnBoolean ifTrue: [
		| nz tBlk fBlk mBlk tVal fVal |
		nz := builder icmp: #ne lhs: cRes rhs: (LLVMValue constantInt: 0 type: cRes type).
		tBlk := function appendBlock: 'rb_t'.
		fBlk := function appendBlock: 'rb_f'.
		mBlk := function appendBlock: 'rb_m'.
		builder condBr: nz then: tBlk else: fBlk.
		builder positionAtEnd: tBlk.
		tVal := builder call: 'llvmir_prim_true_obj' returnType: LLVMType i64 args: #(  ) name: 't_obj'.
		builder br: mBlk.
		builder positionAtEnd: fBlk.
		fVal := builder call: 'llvmir_prim_false_obj' returnType: LLVMType i64 args: #(  ) name: 'f_obj'.
		builder br: mBlk.
		builder positionAtEnd: mBlk.
		^ builder phi: LLVMType i64 incoming: { (tVal -> tBlk). (fVal -> fBlk) } ].

	kind == #ptr ifTrue: [
		^ builder
			  call: 'llvmir_ffi_box_pointer'
			  returnType: LLVMType i64
			  args: { cRes }
			  name: 'ea_ret' ].

	kind == #float ifTrue: [
		| dbl |
		dbl := (retCType at: #bits) = 32
			       ifTrue: [ builder fpext: cRes to: LLVMType double ]
			       ifFalse: [ cRes ].
		^ builder
			  call: 'llvmir_ffi_box_double'
			  returnType: LLVMType i64
			  args: { dbl }
			  name: 'fl_ret' ].

	"Integer return (8, 16, 32, or 64 bits)"
	bits := retCType at: #bits.
	signed := retCType at: #signed.
	bits < 64 ifTrue: [
		i64Val := signed
			          ifTrue: [ builder sext: cRes to: LLVMType i64 ]
			          ifFalse: [ builder zext: cRes to: LLVMType i64 ].
		shifted := builder shl: i64Val by: (LLVMValue i64: 3).
		^ builder or: shifted and: (LLVMValue i64: 1) ].

	"64-bit signed or unsigned return: fast inline SmallInteger check, cold helper fallback"
	^ signed
		  ifTrue: [
			  | sh back fits fastB slowB mergeB smi big |
			  sh := builder shl: cRes by: (LLVMValue i64: 3).
			  back := builder ashr: sh by: (LLVMValue i64: 3).
			  fits := builder icmp: #eq lhs: back rhs: cRes.
			  fastB := function appendBlock: 'bi64_f'.
			  slowB := function appendBlock: 'bi64_s'.
			  mergeB := function appendBlock: 'bi64_m'.
			  builder condBrLikely: fits trueBlock: fastB falseBlock: slowB.
			  builder positionAtEnd: fastB.
			  smi := builder or: sh and: (LLVMValue i64: 1).
			  builder br: mergeB.
			  builder positionAtEnd: slowB.
			  big := builder call: 'llvmir_ffi_box_i64' returnType: LLVMType i64 args: { cRes } name: 'bi64'.
			  builder br: mergeB.
			  builder positionAtEnd: mergeB.
			  builder phi: LLVMType i64 incoming: { (smi -> fastB). (big -> slowB) } ]
		  ifFalse: [
			  | hi fits fastB slowB mergeB sh smi big |
			  hi := builder lshr: cRes by: (LLVMValue i64: 60).
			  fits := builder icmp: #eq lhs: hi rhs: (LLVMValue i64: 0).
			  fastB := function appendBlock: 'bu64_f'.
			  slowB := function appendBlock: 'bu64_s'.
			  mergeB := function appendBlock: 'bu64_m'.
			  builder condBrLikely: fits trueBlock: fastB falseBlock: slowB.
			  builder positionAtEnd: fastB.
			  sh := builder shl: cRes by: (LLVMValue i64: 3).
			  smi := builder or: sh and: (LLVMValue i64: 1).
			  builder br: mergeB.
			  builder positionAtEnd: slowB.
			  big := builder call: 'llvmir_ffi_box_u64' returnType: LLVMType i64 args: { cRes } name: 'bu64'.
			  builder br: mergeB.
			  builder positionAtEnd: mergeB.
			  builder phi: LLVMType i64 incoming: { (smi -> fastB). (big -> slowB) } ]
]

{ #category : 'private - lowering' }
LLVMUFFIStubCompiler >> emitFollowPtrOopAndLoadHeader: ptrOopVal prefix: pref [
	"Given a verified non-zero Spur64 pointer Oop, load its 64-bit Spur header and transparently hop across SPUR_FWD_PUN (classIndex == 8) forwarders left by recent #pinInMemory / #becomeForward: before the next scavenge."

	| entryBlk fwdBlk fwdHdrBlk readyBlk p0 h0 ci0 fOop fIsPtr p1 h1 ci1 resPtr resHdr |
	entryBlk := builder currentBlock.
	fwdBlk := function appendBlock: pref , '_fwd'.
	fwdHdrBlk := function appendBlock: pref , '_fhdr'.
	readyBlk := function appendBlock: pref , '_rdy'.

	p0 := builder intToPtr: ptrOopVal type: LLVMType ptr.
	h0 := builder load: LLVMType i64 from: p0 align: 8 tbaa: module tbaaSpurHeaderId.
	ci0 := builder and: h0 and: (LLVMValue i64: 16r3FFFFF).
	builder
		condBrLikely: (builder icmp: #ne lhs: ci0 rhs: (LLVMValue i64: 8))
		trueBlock: readyBlk
		falseBlock: fwdBlk.

	builder positionAtEnd: fwdBlk.
	fOop := builder
		        call: 'llvmir_ffi_follow_fwd'
		        returnType: LLVMType i64
		        args: { ptrOopVal }
		        name: pref , '_fo'.
	fIsPtr := builder
		          and: (builder icmp: #eq lhs: (builder and: fOop and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 0))
		          and: (builder icmp: #ne lhs: fOop rhs: (LLVMValue i64: 0)).
	builder condBrLikely: fIsPtr trueBlock: fwdHdrBlk falseBlock: bailPc0Block.

	builder positionAtEnd: fwdHdrBlk.
	p1 := builder intToPtr: fOop type: LLVMType ptr.
	h1 := builder load: LLVMType i64 from: p1 align: 8 tbaa: module tbaaSpurHeaderId.
	ci1 := builder and: h1 and: (LLVMValue i64: 16r3FFFFF).
	builder
		condBrLikely: (builder icmp: #ugt lhs: ci1 rhs: (LLVMValue i64: 8))
		trueBlock: readyBlk
		falseBlock: bailPc0Block.

	builder positionAtEnd: readyBlk.
	resPtr := builder phi: LLVMType ptr incoming: { (p0 -> entryBlk). (p1 -> fwdHdrBlk) }.
	resHdr := builder phi: LLVMType i64 incoming: { (h0 -> entryBlk). (h1 -> fwdHdrBlk) }.
	^ { resPtr. resHdr }
]

{ #category : 'private - lowering' }
LLVMUFFIStubCompiler >> emitIndirectCCallTo: cFnPtr args: argValues paramSpecs: paramSpecs returnCType: retCType [

	| retType retAttr argStr outReg line |
	retType := retCType at: #llvmType.
	retAttr := self cAbiAttrForCType: retCType.
	argStr := String streamContents: [ :s |
		          1 to: argValues size do: [ :i |
			          | v pAttr |
			          i > 1 ifTrue: [ s nextPutAll: ', ' ].
			          v := argValues at: i.
			          pAttr := self cAbiAttrForCType: ((paramSpecs at: i) at: #cType).
			          s nextPutAll: v type irString.
			          pAttr isEmpty ifFalse: [
				          s
					          space;
					          nextPutAll: pAttr ].
			          s
				          space;
				          nextPutAll: v irOperand ] ].
	retType = LLVMType void
		ifTrue: [
			builder currentBlock addInstruction:
				'call void ' , cFnPtr irOperand , '(' , argStr , ')'.
			^ nil ]
		ifFalse: [
			outReg := builder newRegisterPrefixed: 'ffi_res' type: retType.
			line := String streamContents: [ :s |
				        s
					        nextPutAll: outReg irOperand;
					        nextPutAll: ' = call '.
				        retAttr isEmpty ifFalse: [
					        s
						        nextPutAll: retAttr;
						        space ].
				        s
					        nextPutAll: retType irString;
					        space;
					        nextPutAll: cFnPtr irOperand;
					        nextPut: $(;
					        nextPutAll: argStr;
					        nextPut: $) ].
			builder currentBlock addInstruction: line.
			^ outReg ]
]

{ #category : 'private - lowering' }
LLVMUFFIStubCompiler >> emitLoadFixedPointerSlot: zeroBasedSlot fromObjectOop: objOopVal prefix: pref [

	| tag isPtr okObjBlk loadSlotBlk pair rPtr hdr64 fmt fmtOk1 fmtOk3 fmtOk ns nsOk cond |
	tag := builder and: objOopVal and: (LLVMValue i64: 7).
	isPtr := builder
		         and: (builder icmp: #eq lhs: tag rhs: (LLVMValue i64: 0))
		         and: (builder icmp: #ne lhs: objOopVal rhs: (LLVMValue i64: 0)).
	okObjBlk := function appendBlock: pref , '_hdr'.
	loadSlotBlk := function appendBlock: pref , '_ld'.
	builder condBrLikely: isPtr trueBlock: okObjBlk falseBlock: bailPc0Block.

	builder positionAtEnd: okObjBlk.
	pair := self emitFollowPtrOopAndLoadHeader: objOopVal prefix: pref.
	rPtr := pair first.
	hdr64 := pair second.
	fmt := builder and: (builder lshr: hdr64 by: (LLVMValue i64: 24)) and: (LLVMValue i64: 31).
	fmtOk1 := builder icmp: #eq lhs: fmt rhs: (LLVMValue i64: 1).
	fmtOk3 := builder icmp: #eq lhs: fmt rhs: (LLVMValue i64: 3).
	fmtOk := builder or: fmtOk1 and: fmtOk3.
	ns := builder lshr: hdr64 by: (LLVMValue i64: 56).
	nsOk := builder icmp: #ugt lhs: ns rhs: (LLVMValue i64: zeroBasedSlot).
	cond := builder
		        and: (builder
				         icmp: #ugt
				         lhs: (builder and: hdr64 and: (LLVMValue i64: 16r3FFFFF))
				         rhs: (LLVMValue i64: 8))
		        and: (builder and: fmtOk and: nsOk).
	builder condBrLikely: cond trueBlock: loadSlotBlk falseBlock: bailPc0Block.

	builder positionAtEnd: loadSlotBlk.
	^ builder
		  load: LLVMType i64
		  from: (builder gepI8: rPtr offset: 8 + (zeroBasedSlot * 8))
		  align: 8
		  tbaa: module tbaaSpurPayloadId
]

{ #category : 'private - lowering' }
LLVMUFFIStubCompiler >> emitLoadSourceValue: srcSpec index: idx numMethodArgs: numMethodArgs [

	| kind argOff aPtr rcvr baseOop litIdx mPtr |
	kind := srcSpec first.
	kind == #arg ifTrue: [
		argOff := LLVMAOTFrameModel tempFpOffset: srcSpec second numArgs: numMethodArgs.
		aPtr := builder gepI8: fpArg offset: argOff.
		^ builder load: LLVMType i64 from: aPtr align: 8 tbaa: module tbaaStackFrameId ].
	kind == #self ifTrue: [
		^ builder
			  load: LLVMType i64
			  from: (builder gepI8: fpArg offset: LLVMAOTFrameModel foxIFReceiver)
			  align: 8
			  tbaa: module tbaaStackFrameId ].
	kind == #rcvrVar ifTrue: [
		rcvr := builder
			        load: LLVMType i64
			        from: (builder gepI8: fpArg offset: LLVMAOTFrameModel foxIFReceiver)
			        align: 8
			        tbaa: module tbaaStackFrameId.
		^ self
			  emitLoadFixedPointerSlot: srcSpec second
			  fromObjectOop: rcvr
			  prefix: 'rv_' , idx asString ].
	kind == #instVarOf ifTrue: [
		baseOop := self
			           emitLoadSourceValue: srcSpec second
			           index: idx
			           numMethodArgs: numMethodArgs.
		^ self
			  emitLoadFixedPointerSlot: srcSpec third
			  fromObjectOop: baseOop
			  prefix: 'iv_' , idx asString ].
	kind == #constLit ifTrue: [
		litIdx := srcSpec third.
		mPtr := builder intToPtr: methodArg type: LLVMType ptr.
		^ builder
			  load: LLVMType i64
			  from: (builder gepI8: mPtr offset: 16 + ((litIdx - 1) * 8))
			  align: 8 ].
	self error: 'Unexpected FFI parameter source: ' , srcSpec printString
]

{ #category : 'private - lowering' }
LLVMUFFIStubCompiler >> emitLoadValidatedAddressFromExternalAddressOop: eaOopVal classIndex: eaClassIdx prefix: pref requireNonNull: nonNullBool nextBlock: nextBlk [

	| isPtr hdrBlk loadBlk eaPtr hdr64 ci fmt ns ok addr cond |
	isPtr := builder
		         and: (builder icmp: #eq lhs: (builder and: eaOopVal and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 0))
		         and: (builder icmp: #ne lhs: eaOopVal rhs: (LLVMValue i64: 0)).
	hdrBlk := function appendBlock: pref , '_hdr'.
	loadBlk := function appendBlock: pref , '_ld'.
	builder condBrLikely: isPtr trueBlock: hdrBlk falseBlock: bailPc0Block.

	builder positionAtEnd: hdrBlk.
	eaPtr := builder intToPtr: eaOopVal type: LLVMType ptr.
	hdr64 := builder load: LLVMType i64 from: eaPtr align: 8 tbaa: module tbaaSpurHeaderId.
	ci := builder and: hdr64 and: (LLVMValue i64: 16r3FFFFF).
	fmt := builder and: (builder lshr: hdr64 by: (LLVMValue i64: 24)) and: (LLVMValue i64: 31).
	ns := builder lshr: hdr64 by: (LLVMValue i64: 56).
	ok := builder
		      and: (builder icmp: #eq lhs: ci rhs: (LLVMValue i64: eaClassIdx))
		      and: (builder
				       and: (builder icmp: #eq lhs: fmt rhs: (LLVMValue i64: 16))
				       and: (builder icmp: #uge lhs: ns rhs: (LLVMValue i64: 1))).
	builder condBrLikely: ok trueBlock: loadBlk falseBlock: bailPc0Block.

	builder positionAtEnd: loadBlk.
	addr := builder load: LLVMType ptr from: (builder gepI8: eaPtr offset: 8) align: 8.
	nonNullBool
		ifTrue: [
			cond := builder icmp: #ne lhs: addr rhs: LLVMValue nullPtr.
			builder condBrLikely: cond trueBlock: nextBlk falseBlock: bailPc0Block ]
		ifFalse: [ builder br: nextBlk ].
	^ addr
]

{ #category : 'private - lowering' }
LLVMUFFIStubCompiler >> emitLoadValidatedFunctionPointerFromSpec: spec FailureBlock: failBlk [

	| ef def paramsObj retTypeObj efIdHash defIdHash paramsIdHash retIdHash efClassIdx defClassIdx eaClassIdx efLitIdx mPtr efOop isPtr efHdrBlk efPtr efHdr64 efCi efHash efNs efOk efSlotsBlk efHandleOop defOop defHandleOop afterDefAddr afterFnAddr cFn |
	ef := spec at: #ef.
	def := [ ef definition ] on: Error do: [ nil ].
	paramsObj := def ifNotNil: [ [ def parameterTypes ] on: Error do: [ nil ] ].
	retTypeObj := def ifNotNil: [ [ def returnType ] on: Error do: [ nil ] ].
	efIdHash := ef basicIdentityHash.
	defIdHash := def ifNil: [ 0 ] ifNotNil: [ def basicIdentityHash ].
	paramsIdHash := paramsObj ifNil: [ 0 ] ifNotNil: [ paramsObj basicIdentityHash ].
	retIdHash := retTypeObj ifNil: [ 0 ] ifNotNil: [ retTypeObj basicIdentityHash ].
	efClassIdx := self classIndexOfGlobalNamed: #TFExternalFunction.
	defClassIdx := self classIndexOfGlobalNamed: #TFFunctionDefinition.
	eaClassIdx := self classIndexOfGlobalNamed: #ExternalAddress.
	(efIdHash > 0 and: [
		 defIdHash > 0 and: [
			 paramsIdHash > 0 and: [
				 retIdHash > 0 and: [
					 efClassIdx > 0 and: [ defClassIdx > 0 and: [ eaClassIdx > 0 ] ] ] ] ] ])
		ifFalse: [
			LLVMOrcUnsupportedMethod
				signalFor: (spec at: #method)
				reason: 'Missing UnifiedFFI runtime class indices' ].

	efLitIdx := spec at: #efLitIdx.
	mPtr := builder intToPtr: methodArg type: LLVMType ptr.
	efOop := builder
		         load: LLVMType i64
		         from: (builder gepI8: mPtr offset: 16 + ((efLitIdx - 1) * 8))
		         align: 8.
	isPtr := builder
		         and: (builder icmp: #eq lhs: (builder and: efOop and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 0))
		         and: (builder icmp: #ne lhs: efOop rhs: (LLVMValue i64: 0)).
	efHdrBlk := function appendBlock: 'ef_hdr'.
	efSlotsBlk := function appendBlock: 'ef_slots'.
	builder condBrLikely: isPtr trueBlock: efHdrBlk falseBlock: failBlk.

	builder positionAtEnd: efHdrBlk.
	efPtr := builder intToPtr: efOop type: LLVMType ptr.
	efHdr64 := builder load: LLVMType i64 from: efPtr align: 8 tbaa: module tbaaSpurHeaderId.
	efCi := builder and: efHdr64 and: (LLVMValue i64: 16r3FFFFF).
	efHash := builder and: (builder lshr: efHdr64 by: (LLVMValue i64: 32)) and: (LLVMValue i64: 16r3FFFFF).
	efNs := builder lshr: efHdr64 by: (LLVMValue i64: 56).
	efOk := builder
		        and: (builder icmp: #eq lhs: efCi rhs: (LLVMValue i64: efClassIdx))
		        and: (builder
				         and: (builder icmp: #eq lhs: efHash rhs: (LLVMValue i64: efIdHash))
				         and: (builder icmp: #uge lhs: efNs rhs: (LLVMValue i64: 2))).
	builder condBrLikely: efOk trueBlock: efSlotsBlk falseBlock: failBlk.

	builder positionAtEnd: efSlotsBlk.
	efHandleOop := builder load: LLVMType i64 from: (builder gepI8: efPtr offset: 8) align: 8.
	defOop := builder load: LLVMType i64 from: (builder gepI8: efPtr offset: 16) align: 8.
	defHandleOop := self
		                emitValidateDefinitionOop: defOop
		                classIndex: defClassIdx
		                defHash: defIdHash
		                paramsHash: paramsIdHash
		                retHash: retIdHash
		                failureBlock: failBlk.

	afterDefAddr := function appendBlock: 'ef_fn_chk'.
	self
		emitLoadValidatedAddressFromExternalAddressOop: defHandleOop
		classIndex: eaClassIdx
		prefix: 'cif_ea'
		requireNonNull: true
		nextBlock: afterDefAddr.

	builder positionAtEnd: afterDefAddr.
	afterFnAddr := function appendBlock: 'args_entry'.
	cFn := self
		       emitLoadValidatedAddressFromExternalAddressOop: efHandleOop
		       classIndex: eaClassIdx
		       prefix: 'fn_ea'
		       requireNonNull: true
		       nextBlock: afterFnAddr.
	builder positionAtEnd: afterFnAddr.
	^ cFn
]

{ #category : 'private - lowering' }
LLVMUFFIStubCompiler >> emitMatchAnyClassIndex: ciI64 in: classIdxArray [

	| acc |
	classIdxArray isEmpty ifTrue: [ ^ LLVMValue i1: false ].
	acc := builder icmp: #eq lhs: ciI64 rhs: (LLVMValue i64: classIdxArray first).
	2 to: classIdxArray size do: [ :i |
		acc := builder
			       or: acc
			       and: (builder icmp: #eq lhs: ciI64 rhs: (LLVMValue i64: (classIdxArray at: i))) ].
	^ acc
]

{ #category : 'private - lowering' }
LLVMUFFIStubCompiler >> emitUnboxFFICallbackFrom: objPtr classIndex: ci format: fmt numSlots: ns index: idx mergeBlock: hMergeBlk [
	"Emit Case 5 for initialized FFICallback -> slot 0 backendCallback (TFCallback) -> slot 0 handle (ExternalAddress), answering (cbHandleOop -> cbSlotBlk) or nil if FFICallback/TFCallback are absent."

	| ffiCbCi tfCbCi isCb cbLoadBlk cbHdrBlk cbSlotBlk cbBack cbSpec cbBlk cbOk cbPtr cbHdr64 cbCi cbFmt cbNs cbValid cbHandleOop |
	ffiCbCi := self classIndexOfGlobalNamed: #FFICallback.
	tfCbCi := self classIndexOfGlobalNamed: #TFCallback.
	(ffiCbCi > 8 and: [ tfCbCi > 8 ]) ifFalse: [
		builder br: bailPc0Block.
		^ nil ].

	cbLoadBlk := function appendBlock: 'up_cbld_' , idx asString.
	cbHdrBlk := function appendBlock: 'up_cbhdr_' , idx asString.
	cbSlotBlk := function appendBlock: 'up_cbs_' , idx asString.

	isCb := builder
		        and: (builder icmp: #eq lhs: ci rhs: (LLVMValue i64: ffiCbCi))
		        and: (builder
				         and: (builder icmp: #eq lhs: fmt rhs: (LLVMValue i64: 1))
				         and: (builder icmp: #uge lhs: ns rhs: (LLVMValue i64: 3))).
	builder condBr: isCb then: cbLoadBlk else: bailPc0Block.

	builder positionAtEnd: cbLoadBlk.
	cbBack := builder load: LLVMType i64 from: (builder gepI8: objPtr offset: 8) align: 8.
	cbSpec := builder load: LLVMType i64 from: (builder gepI8: objPtr offset: 16) align: 8.
	cbBlk := builder load: LLVMType i64 from: (builder gepI8: objPtr offset: 24) align: 8.
	cbOk := builder
		        and: (builder
				         and: (builder icmp: #ne lhs: cbSpec rhs: vmNil)
				         and: (builder icmp: #ne lhs: cbBlk rhs: vmNil))
		        and: (builder
				         and: (builder icmp: #ne lhs: cbBack rhs: vmNil)
				         and: (builder
						          and: (builder icmp: #eq lhs: (builder and: cbBack and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 0))
						          and: (builder icmp: #ne lhs: cbBack rhs: (LLVMValue i64: 0)))).
	builder condBrLikely: cbOk trueBlock: cbHdrBlk falseBlock: bailPc0Block.

	builder positionAtEnd: cbHdrBlk.
	cbPtr := builder intToPtr: cbBack type: LLVMType ptr.
	cbHdr64 := builder load: LLVMType i64 from: cbPtr align: 8 tbaa: module tbaaSpurHeaderId.
	cbCi := builder and: cbHdr64 and: (LLVMValue i64: 16r3FFFFF).
	cbFmt := builder and: (builder lshr: cbHdr64 by: (LLVMValue i64: 24)) and: (LLVMValue i64: 31).
	cbNs := builder lshr: cbHdr64 by: (LLVMValue i64: 56).
	cbValid := builder
		           and: (builder icmp: #eq lhs: cbCi rhs: (LLVMValue i64: tfCbCi))
		           and: (builder
				            and: (builder icmp: #eq lhs: cbFmt rhs: (LLVMValue i64: 1))
				            and: (builder icmp: #uge lhs: cbNs rhs: (LLVMValue i64: 1))).
	builder condBrLikely: cbValid trueBlock: cbSlotBlk falseBlock: bailPc0Block.

	builder positionAtEnd: cbSlotBlk.
	cbHandleOop := builder load: LLVMType i64 from: (builder gepI8: cbPtr offset: 8) align: 8.
	builder br: hMergeBlk.
	^ cbHandleOop -> cbSlotBlk
]

{ #category : 'private - lowering' }
LLVMUFFIStubCompiler >> emitUnboxIntegerOop: oopVal cType: cType marshall: sendKind index: idx [

	| bits signed llvmTy tag isSmi smiBlk rngBlk okBlk val minVal maxVal inRng allowChar charChkBlk charBlk doneBlk chVal chOk chPassBlk chI8 |
	sendKind == #tfBoolean ifTrue: [
		| trueObj isTrue bit |
		trueObj := builder
			           loadInvariant: LLVMType i64
			           from: (builder gepI8: vmArg offset: (targetLayout ifNil: [ LLVMTargetLayout defaultOffline ]) offTrueObj)
			           align: 8
			           tbaa: module tbaaVmHotStateId.
		isTrue := builder icmp: #eq lhs: oopVal rhs: trueObj.
		llvmTy := cType at: #llvmType.
		bit := builder zext: isTrue to: llvmTy.
		^ bit ].

	bits := cType at: #bits.
	signed := cType at: #signed.
	llvmTy := cType at: #llvmType.
	allowChar := sendKind == #asInteger or: [
		             sendKind == #none and: [ (cType at: #code) = 13 ] ].
	bits < 64 ifTrue: [
		signed
			ifTrue: [
				minVal := 0 - (1 bitShift: bits - 1).
				maxVal := (1 bitShift: bits - 1) - 1 ]
			ifFalse: [
				minVal := 0.
				maxVal := (1 bitShift: bits) - 1 ] ].

	tag := builder and: oopVal and: (LLVMValue i64: 7).
	isSmi := builder icmp: #eq lhs: tag rhs: (LLVMValue i64: 1).
	smiBlk := function appendBlock: 'ui_smi_' , idx asString.
	doneBlk := function appendBlock: 'ui_dn_' , idx asString.

	allowChar
		ifTrue: [
			charChkBlk := function appendBlock: 'ui_cchk_' , idx asString.
			builder condBrLikely: isSmi trueBlock: smiBlk falseBlock: charChkBlk ]
		ifFalse: [
			builder condBrLikely: isSmi trueBlock: smiBlk falseBlock: bailPc0Block ].

	builder positionAtEnd: smiBlk.
	val := builder ashr: oopVal by: (LLVMValue i64: 3).
	bits = 64
		ifTrue: [
			signed
				ifTrue: [
					okBlk := smiBlk.
					builder br: doneBlk ]
				ifFalse: [
					inRng := builder icmp: #sge lhs: val rhs: (LLVMValue i64: 0).
					okBlk := function appendBlock: 'ui_ok_' , idx asString.
					builder condBrLikely: inRng trueBlock: okBlk falseBlock: bailPc0Block.
					builder positionAtEnd: okBlk.
					builder br: doneBlk ] ]
		ifFalse: [
			rngBlk := builder
				          icmp: #ult
				          lhs: (builder sub: val and: (LLVMValue i64: minVal))
				          rhs: (LLVMValue i64: maxVal - minVal + 1).
			okBlk := function appendBlock: 'ui_ok_' , idx asString.
			builder condBrLikely: rngBlk trueBlock: okBlk falseBlock: bailPc0Block.
			builder positionAtEnd: okBlk.
			val := builder trunc: val to: llvmTy.
			builder br: doneBlk ].

	allowChar ifFalse: [
		builder positionAtEnd: doneBlk.
		^ val ].

	"Character immediate (tag == 2): code point = oopVal >>> 3 (>= 0), range-checked against cType"
	builder positionAtEnd: charChkBlk.
	charBlk := function appendBlock: 'ui_chr_' , idx asString.
	builder
		condBrLikely: (builder icmp: #eq lhs: tag rhs: (LLVMValue i64: 2))
		trueBlock: charBlk
		falseBlock: bailPc0Block.
	builder positionAtEnd: charBlk.
	chVal := builder lshr: oopVal by: (LLVMValue i64: 3).
	bits = 64
		ifTrue: [
			chPassBlk := charBlk.
			chI8 := chVal.
			builder br: doneBlk ]
		ifFalse: [
			chOk := builder icmp: #ule lhs: chVal rhs: (LLVMValue i64: maxVal).
			chPassBlk := function appendBlock: 'ui_cok_' , idx asString.
			builder condBrLikely: chOk trueBlock: chPassBlk falseBlock: bailPc0Block.
			builder positionAtEnd: chPassBlk.
			chI8 := builder trunc: chVal to: llvmTy.
			builder br: doneBlk ].

	builder positionAtEnd: doneBlk.
	^ builder phi: llvmTy incoming: { (val -> okBlk). (chI8 -> chPassBlk) }
]

{ #category : 'private - lowering' }
LLVMUFFIStubCompiler >> emitUnboxParameter: pSpec index: idx numMethodArgs: numMethodArgs [

	| srcSpec cType sendKind kind oopVal dbl |
	srcSpec := pSpec at: #source.
	cType := pSpec at: #cType.
	sendKind := pSpec at: #marshall.
	kind := cType at: #kind.

	srcSpec first == #constImm ifTrue: [ ^ srcSpec second ].

	oopVal := self emitLoadSourceValue: srcSpec index: idx numMethodArgs: numMethodArgs.
	kind == #int ifTrue: [
		^ self emitUnboxIntegerOop: oopVal cType: cType marshall: sendKind index: idx ].
	kind == #float ifTrue: [
		dbl := LLVMAOTRuntimeABI
			       emitIsBoxedFloatOn: builder
			       function: function
			       value: oopVal
			       allowSmi: sendKind == #asFloat
			       failBlock: bailPc0Block.
		^ (cType at: #bits) = 32
			  ifTrue: [ builder fptrunc: dbl to: LLVMType float ]
			  ifFalse: [ dbl ] ].
	kind == #ptr ifTrue: [
		sendKind == #forcePinOopAddress ifTrue: [
			^ self emitUnboxPinnedOopPayload: oopVal index: idx ].
		^ self emitUnboxPointerOop: oopVal index: idx ].
	self error: 'Unsupported FFI C type kind: ' , kind printString
]

{ #category : 'private - lowering' }
LLVMUFFIStubCompiler >> emitUnboxPinnedOopPayload: oopVal index: idx [
	"Fast path for PointerUtils oopForObjectForcePinInMemory: anObject -> oop + 8 when already pinned and non-forwarded (bails to pc = 0 on first unpinned call so Pharo pins it once)."

	| isPtr hdrBlk pinBlk pair objPtr hdr64 ci isPinned |
	isPtr := builder
		         and: (builder icmp: #eq lhs: (builder and: oopVal and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 0))
		         and: (builder icmp: #ne lhs: oopVal rhs: (LLVMValue i64: 0)).
	hdrBlk := function appendBlock: 'fp_hdr_' , idx asString.
	pinBlk := function appendBlock: 'fp_ok_' , idx asString.
	builder condBrLikely: isPtr trueBlock: hdrBlk falseBlock: bailPc0Block.

	builder positionAtEnd: hdrBlk.
	pair := self emitFollowPtrOopAndLoadHeader: oopVal prefix: 'fp_' , idx asString.
	objPtr := pair first.
	hdr64 := pair second.
	ci := builder and: hdr64 and: (LLVMValue i64: 16r3FFFFF).
	isPinned := builder
		            icmp: #ne
		            lhs: (builder and: hdr64 and: (LLVMValue i64: (1 bitShift: 30)))
		            rhs: (LLVMValue i64: 0).
	builder
		condBrLikely: (builder and: (builder icmp: #ugt lhs: ci rhs: (LLVMValue i64: 8)) and: isPinned)
		trueBlock: pinBlk
		falseBlock: bailPc0Block.

	builder positionAtEnd: pinBlk.
	^ builder gepI8: objPtr offset: 8
]

{ #category : 'private - lowering' }
LLVMUFFIStubCompiler >> emitUnboxPointerOop: oopVal index: idx [

	| eaCi pinnedCis handleCis isNil nilEntryBlk nonNilBlk isPtr ptrHdrBlk pair objPtr hdr64 ci fmt ns isEa eaLoadBlk eaVal chkPinBlk isPinned isPinCls pinLoadBlk pinPtr chkHdlBlk isHdlCls hdlSlotBlk hdlOop chkCbBlk cbIncoming hMergeBlk hOop doneBlk incoming |
	eaCi := self classIndexOfGlobalNamed: #ExternalAddress.
	pinnedCis := self pinnedRawBufferClassIndices.
	handleCis := self directSlot0HandleClassIndices.

	nilEntryBlk := builder currentBlock.
	nonNilBlk := function appendBlock: 'up_nn_' , idx asString.
	ptrHdrBlk := function appendBlock: 'up_hdr_' , idx asString.
	eaLoadBlk := function appendBlock: 'up_ea_' , idx asString.
	chkPinBlk := function appendBlock: 'up_cpin_' , idx asString.
	pinLoadBlk := function appendBlock: 'up_pin_' , idx asString.
	chkHdlBlk := function appendBlock: 'up_chdl_' , idx asString.
	hdlSlotBlk := function appendBlock: 'up_hs_' , idx asString.
	chkCbBlk := function appendBlock: 'up_ccb_' , idx asString.
	hMergeBlk := function appendBlock: 'up_hm_' , idx asString.
	doneBlk := function appendBlock: 'up_dn_' , idx asString.
	incoming := OrderedCollection new.

	"Case 1: nil -> NULL"
	isNil := builder icmp: #eq lhs: oopVal rhs: vmNil.
	builder condBr: isNil then: doneBlk else: nonNilBlk.
	incoming add: LLVMValue nullPtr -> nilEntryBlk.

	builder positionAtEnd: nonNilBlk.
	isPtr := builder
		         and: (builder icmp: #eq lhs: (builder and: oopVal and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 0))
		         and: (builder icmp: #ne lhs: oopVal rhs: (LLVMValue i64: 0)).
	builder condBrLikely: isPtr trueBlock: ptrHdrBlk falseBlock: bailPc0Block.

	builder positionAtEnd: ptrHdrBlk.
	pair := self emitFollowPtrOopAndLoadHeader: oopVal prefix: 'up_' , idx asString.
	objPtr := pair first.
	hdr64 := pair second.
	ci := builder and: hdr64 and: (LLVMValue i64: 16r3FFFFF).
	fmt := builder and: (builder lshr: hdr64 by: (LLVMValue i64: 24)) and: (LLVMValue i64: 31).
	ns := builder lshr: hdr64 by: (LLVMValue i64: 56).

	"Case 2: ExternalAddress -> *(ptr *)(obj + 8)"
	isEa := builder
		        and: (builder icmp: #eq lhs: ci rhs: (LLVMValue i64: eaCi))
		        and: (builder
				         and: (builder icmp: #eq lhs: fmt rhs: (LLVMValue i64: 16))
				         and: (builder icmp: #uge lhs: ns rhs: (LLVMValue i64: 1))).
	builder condBrLikely: isEa trueBlock: eaLoadBlk falseBlock: chkPinBlk.

	builder positionAtEnd: eaLoadBlk.
	eaVal := builder load: LLVMType ptr from: (builder gepI8: objPtr offset: 8) align: 8.
	builder br: doneBlk.
	incoming add: eaVal -> eaLoadBlk.

	"Case 3: Already-pinned raw-bits buffer (ByteArray / Float32Array / WordArray / ...) -> obj + 8"
	builder positionAtEnd: chkPinBlk.
	isPinned := builder
		            icmp: #ne
		            lhs: (builder and: hdr64 and: (LLVMValue i64: (1 bitShift: 30)))
		            rhs: (LLVMValue i64: 0).
	isPinCls := self emitMatchAnyClassIndex: ci in: pinnedCis.
	builder
		condBr: (builder and: isPinned and: isPinCls)
		then: pinLoadBlk
		else: chkHdlBlk.

	builder positionAtEnd: pinLoadBlk.
	pinPtr := builder gepI8: objPtr offset: 8.
	builder br: doneBlk.
	incoming add: pinPtr -> pinLoadBlk.

	"Case 4: ExternalObject / FFIExternalObject / FFIExternalReference / FFIExternalArray / FFIValueHolder / FFIExternalValueHolder / TFCallback -> slot 0"
	builder positionAtEnd: chkHdlBlk.
	isHdlCls := builder
		            and: (builder icmp: #uge lhs: ns rhs: (LLVMValue i64: 1))
		            and: (self emitMatchAnyClassIndex: ci in: handleCis).
	builder condBr: isHdlCls then: hdlSlotBlk else: chkCbBlk.

	builder positionAtEnd: hdlSlotBlk.
	hdlOop := builder load: LLVMType i64 from: (builder gepI8: objPtr offset: 8) align: 8.
	builder br: hMergeBlk.

	"Case 5: Initialized FFICallback -> slot 0 backendCallback (TFCallback) -> slot 0 handle (ExternalAddress)"
	builder positionAtEnd: chkCbBlk.
	cbIncoming := self
		              emitUnboxFFICallbackFrom: objPtr
		              classIndex: ci
		              format: fmt
		              numSlots: ns
		              index: idx
		              mergeBlock: hMergeBlk.

	builder positionAtEnd: hMergeBlk.
	hOop := cbIncoming
		        ifNil: [ hdlOop ]
		        ifNotNil: [ builder phi: LLVMType i64 incoming: { (hdlOop -> hdlSlotBlk). cbIncoming } ].
	self
		emitUnwrapSlot0Handle: hOop
		eaClassIdx: eaCi
		pinnedClassIndices: pinnedCis
		index: idx
		mergeBlock: hMergeBlk
		doneBlock: doneBlk
		incoming: incoming.

	builder positionAtEnd: doneBlk.
	^ builder phi: LLVMType ptr incoming: incoming asArray
]

{ #category : 'private - lowering' }
LLVMUFFIStubCompiler >> emitUnwrapSlot0Handle: hOop eaClassIdx: eaCi pinnedClassIndices: pinnedCis index: idx mergeBlock: hMergeBlk doneBlock: doneBlk incoming: incoming [

	| hNotNilBlk hHdrBlk hLoadBlk hChkPinBlk hPinLoadBlk hIsNil hIsPtr pair hPtr hHdr64 hCi hFmt hNs hOk hAddr hIsPinned hIsPinCls hPinAddr |
	hNotNilBlk := function appendBlock: 'up_hnn_' , idx asString.
	hHdrBlk := function appendBlock: 'up_hhdr_' , idx asString.
	hLoadBlk := function appendBlock: 'up_hld_' , idx asString.
	hChkPinBlk := function appendBlock: 'up_hcpin_' , idx asString.
	hPinLoadBlk := function appendBlock: 'up_hpin_' , idx asString.

	hIsNil := builder icmp: #eq lhs: hOop rhs: vmNil.
	builder condBr: hIsNil then: doneBlk else: hNotNilBlk.
	incoming add: LLVMValue nullPtr -> hMergeBlk.

	builder positionAtEnd: hNotNilBlk.
	hIsPtr := builder
		          and: (builder icmp: #eq lhs: (builder and: hOop and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 0))
		          and: (builder icmp: #ne lhs: hOop rhs: (LLVMValue i64: 0)).
	builder condBrLikely: hIsPtr trueBlock: hHdrBlk falseBlock: bailPc0Block.

	builder positionAtEnd: hHdrBlk.
	pair := self emitFollowPtrOopAndLoadHeader: hOop prefix: 'uh_' , idx asString.
	hPtr := pair first.
	hHdr64 := pair second.
	hCi := builder and: hHdr64 and: (LLVMValue i64: 16r3FFFFF).
	hFmt := builder and: (builder lshr: hHdr64 by: (LLVMValue i64: 24)) and: (LLVMValue i64: 31).
	hNs := builder lshr: hHdr64 by: (LLVMValue i64: 56).
	hOk := builder
		       and: (builder icmp: #eq lhs: hCi rhs: (LLVMValue i64: eaCi))
		       and: (builder
				        and: (builder icmp: #eq lhs: hFmt rhs: (LLVMValue i64: 16))
				        and: (builder icmp: #uge lhs: hNs rhs: (LLVMValue i64: 1))).
	builder condBrLikely: hOk trueBlock: hLoadBlk falseBlock: hChkPinBlk.

	builder positionAtEnd: hLoadBlk.
	hAddr := builder load: LLVMType ptr from: (builder gepI8: hPtr offset: 8) align: 8.
	builder br: doneBlk.
	incoming add: hAddr -> hLoadBlk.

	"In-image FFIExternalStructure / FFIValueHolder / FFIExternalValueHolder handle backed by pinned ByteArray -> hPtr + 8"
	builder positionAtEnd: hChkPinBlk.
	hIsPinned := builder
		             icmp: #ne
		             lhs: (builder and: hHdr64 and: (LLVMValue i64: (1 bitShift: 30)))
		             rhs: (LLVMValue i64: 0).
	hIsPinCls := self emitMatchAnyClassIndex: hCi in: pinnedCis.
	builder
		condBrLikely: (builder and: hIsPinned and: hIsPinCls)
		trueBlock: hPinLoadBlk
		falseBlock: bailPc0Block.

	builder positionAtEnd: hPinLoadBlk.
	hPinAddr := builder gepI8: hPtr offset: 8.
	builder br: doneBlk.
	incoming add: hPinAddr -> hPinLoadBlk
]

{ #category : 'private - lowering' }
LLVMUFFIStubCompiler >> emitValidateDefinitionOop: defOop classIndex: defClassIdx defHash: defIdHash paramsHash: paramsIdHash retHash: retIdHash failureBlock: failBlk [

	| defPtrChk defHdrBlk defSlotsBlk defSigBlk defLoadBlk pair defPtr defHdr64 defCi defId defNs defOk paramsOop retOop slotsPtrOk pPair rPair pId rId sigOk |
	defPtrChk := builder
		             and: (builder icmp: #eq lhs: (builder and: defOop and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 0))
		             and: (builder icmp: #ne lhs: defOop rhs: (LLVMValue i64: 0)).
	defHdrBlk := function appendBlock: 'def_hdr'.
	defSlotsBlk := function appendBlock: 'def_sl'.
	defSigBlk := function appendBlock: 'def_sig'.
	defLoadBlk := function appendBlock: 'def_ld'.
	builder condBrLikely: defPtrChk trueBlock: defHdrBlk falseBlock: failBlk.

	builder positionAtEnd: defHdrBlk.
	pair := self emitFollowPtrOopAndLoadHeader: defOop prefix: 'def'.
	defPtr := pair first.
	defHdr64 := pair second.
	defCi := builder and: defHdr64 and: (LLVMValue i64: 16r3FFFFF).
	defId := builder and: (builder lshr: defHdr64 by: (LLVMValue i64: 32)) and: (LLVMValue i64: 16r3FFFFF).
	defNs := builder lshr: defHdr64 by: (LLVMValue i64: 56).
	defOk := builder
		         and: (builder icmp: #eq lhs: defCi rhs: (LLVMValue i64: defClassIdx))
		         and: (builder
				          and: (builder icmp: #eq lhs: defId rhs: (LLVMValue i64: defIdHash))
				          and: (builder icmp: #uge lhs: defNs rhs: (LLVMValue i64: 3))).
	builder condBrLikely: defOk trueBlock: defSlotsBlk falseBlock: failBlk.

	builder positionAtEnd: defSlotsBlk.
	paramsOop := builder load: LLVMType i64 from: (builder gepI8: defPtr offset: 16) align: 8.
	retOop := builder load: LLVMType i64 from: (builder gepI8: defPtr offset: 24) align: 8.
	slotsPtrOk := builder
		              and: (builder
				               and: (builder icmp: #eq lhs: (builder and: paramsOop and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 0))
				               and: (builder icmp: #ne lhs: paramsOop rhs: (LLVMValue i64: 0)))
		              and: (builder
				               and: (builder icmp: #eq lhs: (builder and: retOop and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 0))
				               and: (builder icmp: #ne lhs: retOop rhs: (LLVMValue i64: 0))).
	builder condBrLikely: slotsPtrOk trueBlock: defSigBlk falseBlock: failBlk.

	builder positionAtEnd: defSigBlk.
	pPair := self emitFollowPtrOopAndLoadHeader: paramsOop prefix: 'defp'.
	rPair := self emitFollowPtrOopAndLoadHeader: retOop prefix: 'defr'.
	pId := builder and: (builder lshr: pPair second by: (LLVMValue i64: 32)) and: (LLVMValue i64: 16r3FFFFF).
	rId := builder and: (builder lshr: rPair second by: (LLVMValue i64: 32)) and: (LLVMValue i64: 16r3FFFFF).
	sigOk := builder
		         and: (builder icmp: #eq lhs: pId rhs: (LLVMValue i64: paramsIdHash))
		         and: (builder icmp: #eq lhs: rId rhs: (LLVMValue i64: retIdHash)).
	builder condBrLikely: sigOk trueBlock: defLoadBlk falseBlock: failBlk.

	builder positionAtEnd: defLoadBlk.
	^ builder load: LLVMType i64 from: (builder gepI8: defPtr offset: 8) align: 8
]

{ #category : 'accessing' }
LLVMUFFIStubCompiler >> forceBailSupport [

	^ forceBailSupport == true
]

{ #category : 'accessing' }
LLVMUFFIStubCompiler >> forceBailSupport: aBoolean [

	forceBailSupport := aBoolean
]

{ #category : 'private - decoding' }
LLVMUFFIStubCompiler >> immediateLLVMConstantFor: val cType: cType marshall: sendKind [

	| kind bits signed minVal maxVal |
	kind := cType at: #kind.
	sendKind == #tfBoolean ifTrue: [
		^ LLVMValue
			  constantInt: (val == true ifTrue: [ 1 ] ifFalse: [ 0 ])
			  type: (cType at: #llvmType) ].
	kind == #int ifTrue: [
		bits := cType at: #bits.
		signed := cType at: #signed.
		(val isCharacter and: [ sendKind == #asInteger or: [ (cType at: #code) = 13 ] ])
			ifTrue: [
				| cp |
				cp := val asciiValue.
				(cp >= 0 and: [ cp <= 255 ]) ifFalse: [ ^ nil ].
				^ LLVMValue constantInt: cp type: (cType at: #llvmType) ].
		val isInteger ifFalse: [ ^ nil ].
		bits = 64
			ifTrue: [
				signed
					ifTrue: [
						(val >= -16r8000000000000000 and: [ val <= 16r7FFFFFFFFFFFFFFF ])
							ifFalse: [ ^ nil ] ]
					ifFalse: [
						(val >= 0 and: [ val <= 16rFFFFFFFFFFFFFFFF ]) ifFalse: [ ^ nil ] ] ]
			ifFalse: [
				signed
					ifTrue: [
						minVal := 0 - (1 bitShift: bits - 1).
						maxVal := (1 bitShift: bits - 1) - 1 ]
					ifFalse: [
						minVal := 0.
						maxVal := (1 bitShift: bits) - 1 ].
				(val >= minVal and: [ val <= maxVal ]) ifFalse: [ ^ nil ] ].
		^ LLVMValue constantInt: val type: (cType at: #llvmType) ].
	kind == #float ifTrue: [
		(val isFloat or: [ val isInteger and: [ sendKind == #asFloat ] ]) ifFalse: [ ^ nil ].
		^ (cType at: #bits) = 32
			  ifTrue: [ LLVMValue f32: val asFloat ]
			  ifFalse: [ LLVMValue f64: val asFloat ] ].
	kind == #ptr ifTrue: [
		val isNil ifTrue: [ ^ LLVMValue nullPtr ].
		^ nil ].
	^ nil
]

{ #category : 'private - abi' }
LLVMUFFIStubCompiler >> intCTypeCode: code bits: bits signed: signedBool llvmType: llvmTy [

	^ Dictionary new
		  at: #code put: code;
		  at: #kind put: #int;
		  at: #bits put: bits;
		  at: #signed put: signedBool;
		  at: #llvmType put: llvmTy;
		  yourself
]

{ #category : 'private - decoding' }
LLVMUFFIStubCompiler >> isJumpFalse: anIns [

	^ (anIns opcode between: 192 and: 199) or: [ anIns opcode = 239 ]
]

{ #category : 'private - decoding' }
LLVMUFFIStubCompiler >> isUnconditionalJump: anIns [

	^ (anIns opcode between: 176 and: 183) or: [ anIns opcode = 237 ]
]

{ #category : 'private - decoding' }
LLVMUFFIStubCompiler >> literalIndexOfIdentical: anObject in: aCompiledMethod [

	1 to: aCompiledMethod numLiterals do: [ :i |
		(aCompiledMethod literalAt: i) == anObject ifTrue: [ ^ i ] ].
	^ nil
]

{ #category : 'private - decoding' }
LLVMUFFIStubCompiler >> literalSendSelectorOf: anIns in: aCompiledMethod numArgs: expectedNumArgs [

	| op |
	op := anIns opcode.
	((op between: 128 and: 175) or: [ op = 234 ]) ifFalse: [ ^ nil ].
	anIns sendNumArgs = expectedNumArgs ifFalse: [ ^ nil ].
	^ aCompiledMethod literalAt: anIns literalIndex + 1
]

{ #category : 'private - decoding' }
LLVMUFFIStubCompiler >> parseParamMarshallAt: pos in: insns method: aCompiledMethod cType: cType source: srcSpec [

	| n ins sel kind imm |
	n := insns size.
	kind := cType at: #kind.
	pos <= n ifTrue: [
		ins := insns at: pos.
		sel := self literalSendSelectorOf: ins in: aCompiledMethod numArgs: 0.
		sel == #asInteger ifTrue: [
			kind == #int ifFalse: [ ^ nil ].
			srcSpec first == #constVal ifTrue: [
				imm := self immediateLLVMConstantFor: srcSpec second cType: cType marshall: #asInteger.
				imm ifNil: [ ^ nil ].
				srcSpec at: 1 put: #constImm; at: 2 put: imm ].
			^ { #asInteger. pos + 1 } ].
		sel == #asFloat ifTrue: [
			kind == #float ifFalse: [ ^ nil ].
			srcSpec first == #constVal ifTrue: [
				imm := self immediateLLVMConstantFor: srcSpec second cType: cType marshall: #asFloat.
				imm ifNil: [ ^ nil ].
				srcSpec at: 1 put: #constImm; at: 2 put: imm ].
			^ { #asFloat. pos + 1 } ].
		sel == #tfPointerAddress ifTrue: [
			kind == #ptr ifFalse: [ ^ nil ].
			srcSpec first == #constVal ifTrue: [
				imm := self immediateLLVMConstantFor: srcSpec second cType: cType marshall: #tfPointerAddress.
				imm
					ifNotNil: [ srcSpec at: 1 put: #constImm; at: 2 put: imm ]
					ifNil: [
						srcSpec third ifNil: [ ^ nil ].
						srcSpec at: 1 put: #constLit ] ].
			^ { #tfPointerAddress. pos + 1 } ].

		"PointerUtils oopForObjectForcePinInMemory: pattern: popIntoTemp: T; pushConstant: PointerUtils; pushTemp: T; send: #oopForObjectForcePinInMemory:"
		(kind == #ptr and: [ pos + 3 <= n ]) ifTrue: [
			| p1 p2 p3 p4 t1 t3 puCls |
			p1 := insns at: pos.
			p2 := insns at: pos + 1.
			p3 := insns at: pos + 2.
			p4 := insns at: pos + 3.
			puCls := self constantValueOf: p2 in: aCompiledMethod ifNone: [ nil ].
			(((p1 opcode between: 208 and: 215) or: [ p1 opcode = 242 ])
				 and: [ ((p3 opcode between: 64 and: 75) or: [ p3 opcode = 229 ]) ]) ifTrue: [
				t1 := p1 tempIndex.
				t3 := p3 tempIndex.
				(t1 = t3
					 and: [ t1 >= aCompiledMethod numArgs
					 and: [ puCls == (Smalltalk globals at: #PointerUtils ifAbsent: [ Object ])
					 and: [ (self literalSendSelectorOf: p4 in: aCompiledMethod numArgs: 1)
						       == #oopForObjectForcePinInMemory: ] ] ]) ifTrue: [
					srcSpec first == #constVal ifTrue: [
						srcSpec third ifNil: [ ^ nil ].
						srcSpec at: 1 put: #constLit ].
					^ { #forcePinOopAddress. pos + 4 } ] ] ].

		"TFBooleanType diamond: pushTrue; send #==; jumpFalse Lf; push 1; jump Le; Lf: push 0; Le:"
		(kind == #int and: [ pos + 5 <= n ]) ifTrue: [
			| i1 i2 i3 i4 i5 i6 c1 c4 c6 |
			i1 := insns at: pos.
			i2 := insns at: pos + 1.
			i3 := insns at: pos + 2.
			i4 := insns at: pos + 3.
			i5 := insns at: pos + 4.
			i6 := insns at: pos + 5.
			c1 := self constantValueOf: i1 in: aCompiledMethod ifNone: [ #notConst ].
			c4 := self constantValueOf: i4 in: aCompiledMethod ifNone: [ #notConst ].
			c6 := self constantValueOf: i6 in: aCompiledMethod ifNone: [ #notConst ].
			(c1 == true and: [
				 (i2 opcode = 118 or: [
					  (self literalSendSelectorOf: i2 in: aCompiledMethod numArgs: 1) == #== ]) and: [
					 (self isJumpFalse: i3) and: [
						 i3 jumpTarget = i6 pc and: [
							 c4 == 1 and: [
								 (self isUnconditionalJump: i5) and: [
									 i5 jumpTarget = i6 nextPc and: [ c6 == 0 ] ] ] ] ] ] ]) ifTrue: [
				srcSpec first == #constVal ifTrue: [
					imm := self immediateLLVMConstantFor: srcSpec second cType: cType marshall: #tfBoolean.
					imm ifNil: [ ^ nil ].
					srcSpec at: 1 put: #constImm; at: 2 put: imm ].
				^ { #tfBoolean. pos + 6 } ] ] ].

	"No marshalling send: valid for literal-optimized constants or raw TFBasicType / TFCharType"
	srcSpec first == #constVal ifTrue: [
		imm := self immediateLLVMConstantFor: srcSpec second cType: cType marshall: #none.
		imm
			ifNotNil: [ srcSpec at: 1 put: #constImm; at: 2 put: imm ]
			ifNil: [
				(kind == #ptr and: [ srcSpec third notNil ])
					ifTrue: [ srcSpec at: 1 put: #constLit ]
					ifFalse: [ ^ nil ] ] ].
	^ { #none. pos }
]

{ #category : 'private - decoding' }
LLVMUFFIStubCompiler >> parseReturnTailFrom: pos in: insns method: aCompiledMethod returnCType: retCType [

	| n rem i1 i2 i3 kind code c1 |
	n := insns size.
	rem := n - pos + 1.
	rem <= 0 ifTrue: [ ^ nil ].
	kind := retCType at: #kind.
	code := retCType at: #code.

	"1. pop; returnSelf (void return)"
	rem = 2 ifTrue: [
		i1 := insns at: pos.
		i2 := insns at: pos + 1.
		(i1 opcode = 216 and: [ i2 opcode = 88 and: [ kind == #void ] ]) ifTrue: [
			^ #returnSelf ].
		"2. send: #asCharacter; returnTop (unsigned 8-bit uchar/uint8 -> Character)"
		((self literalSendSelectorOf: i1 in: aCompiledMethod numArgs: 0) == #asCharacter
			 and: [ i2 opcode = 92 and: [ code = 4 or: [ code = 13 ] ] ]) ifTrue: [
			^ #returnCharacter ] ].

	"3. returnTop (non-void scalar or raw ExternalAddress)"
	(rem = 1 and: [ (insns at: pos) opcode = 92 and: [ kind ~~ #void ] ]) ifTrue: [
		^ #returnRaw ].

	"4. pushConstant: 0; send: #~=; returnTop (TFBooleanType / TFBoolean32Type)"
	(rem = 3 and: [ kind == #int ]) ifTrue: [
		i1 := insns at: pos.
		i2 := insns at: pos + 1.
		i3 := insns at: pos + 2.
		c1 := self constantValueOf: i1 in: aCompiledMethod ifNone: [ #notConst ].
		(c1 == 0 and: [
			 (i2 opcode = 103 or: [
				  (self literalSendSelectorOf: i2 in: aCompiledMethod numArgs: 1) == #~= ])
				 and: [ i3 opcode = 92 ] ]) ifTrue: [ ^ #returnBoolean ] ].

	^ nil
]

{ #category : 'private - decoding' }
LLVMUFFIStubCompiler >> parseValueSourceAt: pos in: insns method: aCompiledMethod [

	| n ins op tmpIdx litIdx val baseSpec nextPos slotConst |
	n := insns size.
	ins := insns at: pos.
	op := ins opcode.
	baseSpec := nil.
	((op between: 64 and: 75) or: [ op = 229 ]) ifTrue: [
		tmpIdx := ins tempIndex.
		tmpIdx < aCompiledMethod numArgs ifFalse: [ ^ nil ].
		baseSpec := { #arg. tmpIdx. nil } ].
	baseSpec ifNil: [
		((op between: 0 and: 15) or: [ op = 226 ]) ifTrue: [
			ins ivarIndex < 254 ifFalse: [ ^ nil ].
			baseSpec := { #rcvrVar. ins ivarIndex. nil } ] ].
	baseSpec ifNil: [
		op = 76 ifTrue: [ baseSpec := { #self. 0. nil } ] ].
	baseSpec ifNil: [
		val := self constantValueOf: ins in: aCompiledMethod ifNone: [ ^ nil ].
		litIdx := ((op between: 32 and: 63) or: [ op = 228 ])
			          ifTrue: [ ins literalIndex + 1 ]
			          ifFalse: [ nil ].
		baseSpec := Array with: #constVal with: val with: litIdx ].
	nextPos := pos + 1.

	"Optional chained 1-based `#instVarAt: K` handle extraction (e.g., AthensCairoPathBuilder / AthensCairoPaintMode / FT2Library)"
	(baseSpec first ~~ #constVal and: [ nextPos + 1 <= n ]) ifTrue: [
		slotConst := self constantValueOf: (insns at: nextPos) in: aCompiledMethod ifNone: [ nil ].
		(slotConst isInteger
			 and: [ (slotConst between: 1 and: 254)
			 and: [ (self literalSendSelectorOf: (insns at: nextPos + 1) in: aCompiledMethod numArgs: 1) == #instVarAt: ] ])
			ifTrue: [
				baseSpec := { #instVarOf. baseSpec. slotConst - 1 }.
				nextPos := nextPos + 2 ] ].

	^ { baseSpec. nextPos }
]

{ #category : 'private - class indices' }
LLVMUFFIStubCompiler >> pinnedRawBufferClassIndices [
	"Return non-zero Spur64 classIndices of raw-bits indexable classes whose #tfPointerAddress pins self and answers PointerUtils oopForObject: self."

	| out eaCls |
	out := OrderedCollection new.
	eaCls := Smalltalk globals at: #ExternalAddress ifAbsent: [ nil ].
	#( #ByteArray #ByteString #WideString #Float32Array #Float64Array #WordArray #IntegerArray #Bitmap #DoubleByteArray #DoubleWordArray )
		do: [ :sym |
			Smalltalk globals at: sym ifPresent: [ :cls |
				(cls ~~ eaCls and: [ cls isBits and: [ (cls includesBehavior: CompiledCode) not ] ]) ifTrue: [
					| m |
					m := cls lookupSelector: #tfPointerAddress.
					(m notNil and: [
						 (m hasLiteral: #pinInMemory) and: [ m hasLiteral: #oopForObject: ] ])
						ifTrue: [
							| ci |
							ci := [ cls basicIdentityHash ] on: Error do: [ :ignore | 0 ].
							(ci isInteger and: [ ci > 8 and: [ ci <= 16r3FFFFF ] ]) ifTrue: [
								out add: ci ] ] ] ] ].
	^ out asArray
]

{ #category : 'private - abi' }
LLVMUFFIStubCompiler >> resolveCTypeDescriptor: aTFType forReturn: isReturnBool [

	| cur hops code isWin longBits |
	cur := aTFType.
	hops := 0.
	[ cur notNil and: [
		  hops < 8 and: [
			  (cur class canUnderstand: #typeCode) not and: [ cur respondsTo: #basicType ] ] ] ]
		whileTrue: [
			| next |
			next := [ cur basicType ] on: Error do: [ :ignore | nil ].
			next == cur ifTrue: [ ^ nil ].
			cur := next.
			hops := hops + 1 ].
	(cur isNil or: [ (cur class canUnderstand: #typeCode) not ]) ifTrue: [ ^ nil ].
	code := [ cur instVarNamed: #typeCode ] on: Error do: [ :ignore | nil ].
	(code isInteger and: [ code between: 1 and: 20 ]) ifFalse: [ ^ nil ].
	code = 1 ifTrue: [
		^ isReturnBool
			  ifTrue: [
				  Dictionary new
					  at: #code put: 1;
					  at: #kind put: #void;
					  at: #bits put: 0;
					  at: #signed put: false;
					  at: #llvmType put: LLVMType void;
					  yourself ]
			  ifFalse: [ nil ] ].
	code = 2 ifTrue: [
		^ Dictionary new
			  at: #code put: 2;
			  at: #kind put: #float;
			  at: #bits put: 32;
			  at: #signed put: true;
			  at: #llvmType put: LLVMType float;
			  yourself ].
	code = 3 ifTrue: [
		^ Dictionary new
			  at: #code put: 3;
			  at: #kind put: #float;
			  at: #bits put: 64;
			  at: #signed put: true;
			  at: #llvmType put: LLVMType double;
			  yourself ].
	code = 12 ifTrue: [
		^ Dictionary new
			  at: #code put: 12;
			  at: #kind put: #ptr;
			  at: #bits put: 64;
			  at: #signed put: false;
			  at: #llvmType put: LLVMType ptr;
			  yourself ].

	isWin := (targetTriple notNil and: [
		          (targetTriple asLowercase includesSubstring: 'windows') or: [
			          targetTriple asLowercase includesSubstring: 'mingw' ] ])
		         or: [
			         targetTriple isNil and: [
				         (Smalltalk globals includesKey: #OSPlatform) and: [
					         OSPlatform current isWindows ] ] ].
	longBits := isWin ifTrue: [ 32 ] ifFalse: [ 64 ].

	(#( 4 13 ) includes: code) ifTrue: [
		^ self intCTypeCode: code bits: 8 signed: false llvmType: LLVMType i8 ].
	(#( 8 14 ) includes: code) ifTrue: [
		^ self intCTypeCode: code bits: 8 signed: true llvmType: LLVMType i8 ].
	(#( 5 15 ) includes: code) ifTrue: [
		^ self intCTypeCode: code bits: 16 signed: false llvmType: LLVMType i16 ].
	(#( 9 16 ) includes: code) ifTrue: [
		^ self intCTypeCode: code bits: 16 signed: true llvmType: LLVMType i16 ].
	(#( 6 17 ) includes: code) ifTrue: [
		^ self intCTypeCode: code bits: 32 signed: false llvmType: LLVMType i32 ].
	(#( 10 18 ) includes: code) ifTrue: [
		^ self intCTypeCode: code bits: 32 signed: true llvmType: LLVMType i32 ].
	code = 7 ifTrue: [
		^ self intCTypeCode: code bits: 64 signed: false llvmType: LLVMType i64 ].
	code = 11 ifTrue: [
		^ self intCTypeCode: code bits: 64 signed: true llvmType: LLVMType i64 ].
	code = 19 ifTrue: [
		^ self
			  intCTypeCode: code
			  bits: longBits
			  signed: false
			  llvmType: (longBits = 32 ifTrue: [ LLVMType i32 ] ifFalse: [ LLVMType i64 ]) ].
	code = 20 ifTrue: [
		^ self
			  intCTypeCode: code
			  bits: longBits
			  signed: true
			  llvmType: (longBits = 32 ifTrue: [ LLVMType i32 ] ifFalse: [ LLVMType i64 ]) ].
	^ nil
]

{ #category : 'private' }
LLVMUFFIStubCompiler >> sanitizeSymbolFragment: aString [

	^ String streamContents: [ :s |
		  aString do: [ :ch |
			  (ch isAlphaNumeric or: [ ch == $_ ])
				  ifTrue: [ s nextPut: ch ]
				  ifFalse: [ s nextPut: $_ ] ] ]
]

{ #category : 'accessing' }
LLVMUFFIStubCompiler >> speculativeEpoch [

	^ speculativeEpoch
]

{ #category : 'accessing' }
LLVMUFFIStubCompiler >> speculativeEpoch: anInteger [

	speculativeEpoch := anInteger
]

{ #category : 'accessing' }
LLVMUFFIStubCompiler >> targetLayout [

	^ targetLayout
]

{ #category : 'accessing' }
LLVMUFFIStubCompiler >> targetLayout: aLayout [

	targetLayout := aLayout
]

{ #category : 'accessing' }
LLVMUFFIStubCompiler >> targetTriple [

	^ targetTriple
]

{ #category : 'accessing' }
LLVMUFFIStubCompiler >> targetTriple: aString [

	targetTriple := aString
]

{ #category : 'private - abi' }
LLVMUFFIStubCompiler >> usesNarrowIntExtendAttrs [
	"x86_64 SysV/Win64 and arm64-apple-darwin require signext/zeroext on narrow i8/i16 C-ABI arguments & returns; AAPCS64 (aarch64-linux/elf) omits them."

	| low isAArch64 isApple |
	low := (targetTriple ifNil: [ 'x86_64-unknown-linux-gnu' ]) asLowercase.
	isAArch64 := (low includesSubstring: 'aarch64') or: [ low includesSubstring: 'arm64' ].
	isAArch64 ifFalse: [ ^ true ].
	isApple := (low includesSubstring: 'apple') or: [
		           (low includesSubstring: 'darwin') or: [ low includesSubstring: 'macos' ] ].
	^ isApple
]
