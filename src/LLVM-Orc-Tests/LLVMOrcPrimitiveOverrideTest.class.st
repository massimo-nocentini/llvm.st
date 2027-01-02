"
I verify live-editable VM primitives (Phase 3 Wave 3B): compiling leaf and SIMD C-ABI primitives via `LLVMOrcEngine` (ABI v3), hot-swapping numbered and named VM primitives at runtime, verifying native execution and hot-recompilation, and verifying one-click `#revert` restores exact original VM behavior.
"
Class {
	#name : 'LLVMOrcPrimitiveOverrideTest',
	#superclass : 'TestCase',
	#instVars : [
		'engine',
		'wasEnabled',
		'testClass'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'private - fixtures' }
LLVMOrcPrimitiveOverrideTest >> addOffsetIRNamed: fnName offset: offsetInteger [
	"Build a C-ABI void(void) primitive IR function that reads receiver + 1 SmallInteger arg (or 2 SmallInteger args) and returns a + b + offsetInteger."

	^ String streamContents: [ :s |
		  s
			  nextPutAll: 'declare i64 @llvmir_prim_arg_count()'; lf;
			  nextPutAll: 'declare i64 @llvmir_prim_stack_value(i64)'; lf;
			  nextPutAll: 'declare void @llvmir_prim_pop_then_push(i64, i64)'; lf;
			  nextPutAll: 'declare void @llvmir_prim_fail_for(i64)'; lf; lf;
			  nextPutAll: 'define void @'; nextPutAll: fnName; nextPutAll: '() nounwind {'; lf;
			  nextPutAll: 'entry:'; lf;
			  nextPutAll: '  %argc = call i64 @llvmir_prim_arg_count()'; lf;
			  nextPutAll: '  %ok_argc = icmp eq i64 %argc, 2'; lf;
			  nextPutAll: '  br i1 %ok_argc, label %check_args, label %fail'; lf;
			  nextPutAll: 'check_args:'; lf;
			  nextPutAll: '  %b_oop = call i64 @llvmir_prim_stack_value(i64 0)'; lf;
			  nextPutAll: '  %a_oop = call i64 @llvmir_prim_stack_value(i64 1)'; lf;
			  nextPutAll: '  %a_tag = and i64 %a_oop, 7'; lf;
			  nextPutAll: '  %b_tag = and i64 %b_oop, 7'; lf;
			  nextPutAll: '  %a_smi = icmp eq i64 %a_tag, 1'; lf;
			  nextPutAll: '  %b_smi = icmp eq i64 %b_tag, 1'; lf;
			  nextPutAll: '  %both_smi = and i1 %a_smi, %b_smi'; lf;
			  nextPutAll: '  br i1 %both_smi, label %compute, label %fail'; lf;
			  nextPutAll: 'compute:'; lf;
			  nextPutAll: '  %a = ashr i64 %a_oop, 3'; lf;
			  nextPutAll: '  %b = ashr i64 %b_oop, 3'; lf;
			  nextPutAll: '  %ab = add i64 %a, %b'; lf;
			  nextPutAll: '  %sum = add i64 %ab, '; print: offsetInteger; lf;
			  nextPutAll: '  %sh = shl i64 %sum, 3'; lf;
			  nextPutAll: '  %res = or i64 %sh, 1'; lf;
			  nextPutAll: '  call void @llvmir_prim_pop_then_push(i64 3, i64 %res)'; lf;
			  nextPutAll: '  ret void'; lf;
			  nextPutAll: 'fail:'; lf;
			  nextPutAll: '  call void @llvmir_prim_fail_for(i64 3)'; lf;
			  nextPutAll: '  ret void'; lf;
			  nextPutAll: '}'; lf ]
]

{ #category : 'private - fixtures' }
LLVMOrcPrimitiveOverrideTest >> reverseBytesSimdIRNamed: fnName [
	"Build a C-ABI void(void) primitive IR function that reverses src ByteArray into dst ByteArray using the VM-exported @llvmir_simd_reverse_bytes(dst, src, n) kernel."

	^ String streamContents: [ :s |
		  s
			  nextPutAll: 'declare i64 @llvmir_prim_arg_count()'; lf;
			  nextPutAll: 'declare i64 @llvmir_prim_stack_value(i64)'; lf;
			  nextPutAll: 'declare ptr @llvmir_prim_bytes_data(i64, ptr)'; lf;
			  nextPutAll: 'declare void @llvmir_prim_pop_then_push(i64, i64)'; lf;
			  nextPutAll: 'declare void @llvmir_prim_fail_for(i64)'; lf;
			  nextPutAll: 'declare void @llvmir_simd_reverse_bytes(ptr, ptr, i64)'; lf; lf;
			  nextPutAll: 'define void @'; nextPutAll: fnName; nextPutAll: '() nounwind {'; lf;
			  nextPutAll: 'entry:'; lf;
			  nextPutAll: '  %argc = call i64 @llvmir_prim_arg_count()'; lf;
			  nextPutAll: '  %ok_argc = icmp eq i64 %argc, 2'; lf;
			  nextPutAll: '  br i1 %ok_argc, label %body, label %fail'; lf;
			  nextPutAll: 'body:'; lf;
			  nextPutAll: '  %dst_oop = call i64 @llvmir_prim_stack_value(i64 0)'; lf;
			  nextPutAll: '  %src_oop = call i64 @llvmir_prim_stack_value(i64 1)'; lf;
			  nextPutAll: '  %slen_slot = alloca i64, align 8'; lf;
			  nextPutAll: '  %dlen_slot = alloca i64, align 8'; lf;
			  nextPutAll: '  %sptr = call ptr @llvmir_prim_bytes_data(i64 %src_oop, ptr %slen_slot)'; lf;
			  nextPutAll: '  %dptr = call ptr @llvmir_prim_bytes_data(i64 %dst_oop, ptr %dlen_slot)'; lf;
			  nextPutAll: '  %snull = icmp eq ptr %sptr, null'; lf;
			  nextPutAll: '  %dnull = icmp eq ptr %dptr, null'; lf;
			  nextPutAll: '  %any_null = or i1 %snull, %dnull'; lf;
			  nextPutAll: '  br i1 %any_null, label %fail, label %check_len'; lf;
			  nextPutAll: 'check_len:'; lf;
			  nextPutAll: '  %slen = load i64, ptr %slen_slot, align 8'; lf;
			  nextPutAll: '  %dlen = load i64, ptr %dlen_slot, align 8'; lf;
			  nextPutAll: '  %same_len = icmp eq i64 %slen, %dlen'; lf;
			  nextPutAll: '  br i1 %same_len, label %run_simd, label %fail'; lf;
			  nextPutAll: 'run_simd:'; lf;
			  nextPutAll: '  call void @llvmir_simd_reverse_bytes(ptr %dptr, ptr %sptr, i64 %slen)'; lf;
			  nextPutAll: '  call void @llvmir_prim_pop_then_push(i64 3, i64 %dst_oop)'; lf;
			  nextPutAll: '  ret void'; lf;
			  nextPutAll: 'fail:'; lf;
			  nextPutAll: '  call void @llvmir_prim_fail_for(i64 3)'; lf;
			  nextPutAll: '  ret void'; lf;
			  nextPutAll: '}'; lf ]
]

{ #category : 'running' }
LLVMOrcPrimitiveOverrideTest >> setUp [

	super setUp.
	engine := LLVMOrcEngine default.
	wasEnabled := engine isAvailable
		              ifTrue: [ engine isEnabled ]
		              ifFalse: [ false ].
	engine isAvailable ifTrue: [ engine enable ].
	testClass := Object newAnonymousSubclass.
	testClass compile: 'numberedAdd: a with: b
	<primitive: 580>
	^ a + b'.
	testClass compile: 'namedAdd: a with: b
	<primitive: ''primitiveTestLiveOrcAdd'' module: ''LiveOrcTestPlugin''>
	^ a + b'.
	testClass compile: 'simdReverse: srcBytes into: dstBytes
	<primitive: ''primitiveTestLiveOrcReverse'' module: ''LiveOrcTestPlugin''>
	^ #fallback'
]

{ #category : 'running' }
LLVMOrcPrimitiveOverrideTest >> tearDown [

	engine isAvailable ifTrue: [
		[ engine revertAllPrimitives ] on: Error do: [ :ignore | ].
		wasEnabled
			ifTrue: [ [ engine enable ] on: Error do: [ :ignore | ] ]
			ifFalse: [ [ engine disable ] on: Error do: [ :ignore | ] ] ].
	super tearDown
]

{ #category : 'tests' }
LLVMOrcPrimitiveOverrideTest >> testDisabledPluginRefusesEveryCompilationInTheSameWay [
	"The code tells that the plugin is off ('unsupported operation' is for a VM or plugin that cannot do it at all), and the message tells how to switch it on"

	engine isPrimitiveOverrideSupported ifFalse: [
		self skip: 'LLVMOrcPlugin with primitive overrides is not loaded in this VM' ].
	engine disable.
	{
		[ engine primitiveCompile: 'ir' name: 'unit' opt: 2 ].
		[ engine primitiveCompileBitcode: #[ 1 ] name: 'unit' opt: 2 ].
		[ engine primitiveCompileAsync: 'ir' name: 'unit' opt: 2 semaphoreIndex: 0 ].
		[ engine primitiveCompileObjectIR: 'ir' triple: nil opt: 2 ].
		[ engine primitiveRegister: 1 entry: 0 method: thisContext method flags: 0 ].
		[ engine primitiveInstallGenericDispatcherId: 1 epoch: 1 ir: 'ir' symbol: 'f' opt: 2 ].
		[ engine primitiveInvokePrimitiveUnit: 1 ].
		[ engine primitiveRegisterExternalSymbol: 'f' address: nil ].
		[ engine primitiveLoadLibrary: nil ].
		[ engine primitiveCompilePrimitive: 'ir' symbol: 'f' name: 'unit' opt: 2 ].
		[ engine primitiveRegisterNumberedPrimitive: 1 index: 580 ].
		[ engine primitiveRegisterNamedPrimitive: 1 module: 'LiveOrcTestPlugin' name: 'f' ] } do: [ :call |
		self
			should: call
			raise: LLVMOrcError
			withExceptionDo: [ :error |
				self assert: error errorCode equals: #'no modification'.
				self assert: (error pluginMessage includesSubstring: 'primitiveEnable: true') ] ]
]

{ #category : 'tests' }
LLVMOrcPrimitiveOverrideTest >> testInstallAndRevertNamedPrimitiveLive [

	| obj override vmList |
	engine isPrimitiveOverrideSupported ifFalse: [
		self skip: 'LLVMOrcPlugin with primitive overrides is not loaded in this VM' ].
	obj := testClass new.
	self assert: (obj namedAdd: 3 with: 4) equals: 7.

	override := engine
		            installNamedPrimitive: 'primitiveTestLiveOrcAdd'
		            module: 'LiveOrcTestPlugin'
		            ir: (self addOffsetIRNamed: 'live_named_add_v1' offset: 100)
		            symbol: 'live_named_add_v1'
		            optLevel: 2.
	self assert: override isValid.
	self assert: override isNamed.
	self assert: (obj namedAdd: 3 with: 4) equals: 107.

	vmList := engine vmPrimitiveOverrides.
	self assert: (vmList anySatisfy: [ :d |
			 (d at: #kind) == #named
				 and: [ (d at: #moduleName) = 'LiveOrcTestPlugin'
				 and: [ (d at: #primitiveName) = 'primitiveTestLiveOrcAdd' ] ] ]).

	"Hot-swap live edit v1 -> v2 without restarting VM"
	override := engine
		            installNamedPrimitive: 'primitiveTestLiveOrcAdd'
		            module: 'LiveOrcTestPlugin'
		            ir: (self addOffsetIRNamed: 'live_named_add_v2' offset: 500)
		            symbol: 'live_named_add_v2'
		            optLevel: 2.
	self assert: (obj namedAdd: 3 with: 4) equals: 507.

	"One-click revert restores exact original Smalltalk fallback"
	self assert: override revert.
	self deny: override isValid.
	self assert: (obj namedAdd: 3 with: 4) equals: 7
]

{ #category : 'tests' }
LLVMOrcPrimitiveOverrideTest >> testInstallAndRevertNumberedPrimitiveLive [

	| obj override vmList |
	engine isPrimitiveOverrideSupported ifFalse: [
		self skip: 'LLVMOrcPlugin with primitive overrides is not loaded in this VM' ].
	obj := testClass new.
	self assert: (obj numberedAdd: 10 with: 20) equals: 30.

	override := engine
		            installNumberedPrimitive: 580
		            ir: (self addOffsetIRNamed: 'live_num_580_v1' offset: 1000)
		            symbol: 'live_num_580_v1'
		            optLevel: 2.
	self assert: override isValid.
	self assert: override isNumbered.
	self assert: (obj numberedAdd: 10 with: 20) equals: 1030.

	vmList := engine vmPrimitiveOverrides.
	self assert: (vmList anySatisfy: [ :d |
			 (d at: #kind) == #numbered and: [ (d at: #primitiveNumber) = 580 ] ]).

	"One-click revert restores slot 580 back to original VM entry"
	self assert: override revert.
	self deny: override isValid.
	self assert: (obj numberedAdd: 10 with: 20) equals: 30
]

{ #category : 'tests' }
LLVMOrcPrimitiveOverrideTest >> testInstallAndRevertSimdKernelPrimitiveLive [

	| obj override src dst expected |
	engine isPrimitiveOverrideSupported ifFalse: [
		self skip: 'LLVMOrcPlugin with primitive overrides is not loaded in this VM' ].
	obj := testClass new.
	src := (1 to: 40) asByteArray.
	dst := ByteArray new: 40.
	self assert: (obj simdReverse: src into: dst) equals: #fallback.

	override := engine
		            installNamedPrimitive: 'primitiveTestLiveOrcReverse'
		            module: 'LiveOrcTestPlugin'
		            ir: (self reverseBytesSimdIRNamed: 'live_simd_rev')
		            symbol: 'live_simd_rev'
		            optLevel: 2.
	self assert: override isValid.

	expected := src reversed.
	self assert: (obj simdReverse: src into: dst) == dst.
	self assert: dst equals: expected.

	self assert: override revert.
	self assert: (obj simdReverse: src into: dst) equals: #fallback
]

{ #category : 'tests' }
LLVMOrcPrimitiveOverrideTest >> testRefusedNewVersionKeepsTheInstalledOverride [
	"When the VM refuses to register a new version, its unit is retired and the version before stays installed. When the VM accepts it, the unit of the version before is retired."

	| stubEngineClass |
	stubEngineClass := (LLVMOrcEngine << #LLVMOrcOverrideStubEngine
		                    slots: #( #retired #unregistered #refuses #handles );
		                    package: 'LLVM-Orc-Tests-Temp') install.
	[
		stubEngineClass
			compile: 'retired ^ retired ifNil: [ retired := OrderedCollection new ]';
			compile: 'unregistered ^ unregistered ifNil: [ unregistered := OrderedCollection new ]';
			compile: 'refuses: aBoolean refuses := aBoolean';
			compile: 'isPrimitiveOverrideSupported ^ true';
			compile: 'compilePrimitiveIR: ir symbol: symbol name: name optLevel: optLevel
	handles := (handles ifNil: [ 0 ]) + 1.
	^ LLVMOrcCodeUnit engine: self handle: handles name: name optLevel: optLevel';
			compile: 'primitiveRegisterNamedPrimitive: handle module: module name: name refuses == true ifTrue: [ self error: ''refused'' ]';
			compile: 'primitiveRegisterNumberedPrimitive: handle index: index refuses == true ifTrue: [ self error: ''refused'' ]';
			compile: 'primitiveUnregisterNamedPrimitive: module name: name self unregistered add: { module. name }. ^ true';
			compile: 'primitiveUnregisterNumberedPrimitive: index self unregistered add: index. ^ true';
			compile: 'primitiveRetireUnit: handle self retired add: handle. ^ 1'.
		{
			({ 'AModule'. 'aPrimitive' } -> [ :stub |
			 stub installNamedPrimitive: 'aPrimitive' module: 'AModule' ir: 'ir' symbol: 'aSymbol' ]).
			(580 -> [ :stub | stub installNumberedPrimitive: 580 ir: 'ir' symbol: 'aSymbol' ]) } do: [ :each |
			| install stub first second |
			install := each value.
			stub := stubEngineClass new.
			first := install value: stub.
			stub refuses: true.
			self should: [ install value: stub ] raise: Error.
			self assert: stub retired asArray equals: #( 2 ).
			self assert: first isValid.
			self assert: stub activePrimitiveOverrides asArray equals: { first }.
			stub refuses: false.
			second := install value: stub.
			self assert: stub retired asArray equals: #( 2 1 ).
			self deny: first isValid.
			self assert: stub activePrimitiveOverrides asArray equals: { second }.
			self deny: first revert.
			self assert: stub unregistered isEmpty.
			self assert: second revert.
			self assert: stub unregistered asArray equals: { each key }.
			self assert: stub retired asArray equals: #( 2 1 3 ).
			self assert: stub activePrimitiveOverrides isEmpty ] ]
		ensure: [ stubEngineClass removeFromSystem ]
]

{ #category : 'tests' }
LLVMOrcPrimitiveOverrideTest >> testRevertAllPrimitivesClearsMultipleOverrides [

	| obj o1 o2 |
	engine isPrimitiveOverrideSupported ifFalse: [
		self skip: 'LLVMOrcPlugin with primitive overrides is not loaded in this VM' ].
	obj := testClass new.
	o1 := engine
		      installNumberedPrimitive: 580
		      ir: (self addOffsetIRNamed: 'live_all_num' offset: 7)
		      symbol: 'live_all_num'.
	o2 := engine
		      installNamedPrimitive: 'primitiveTestLiveOrcAdd'
		      module: 'LiveOrcTestPlugin'
		      ir: (self addOffsetIRNamed: 'live_all_named' offset: 9)
		      symbol: 'live_all_named'.
	self assert: (obj numberedAdd: 1 with: 2) equals: 10.
	self assert: (obj namedAdd: 1 with: 2) equals: 12.

	self assert: engine revertAllPrimitives >= 2.
	self deny: o1 isValid.
	self deny: o2 isValid.
	self assert: engine activePrimitiveOverrides isEmpty.
	self assert: (obj numberedAdd: 1 with: 2) equals: 3.
	self assert: (obj namedAdd: 1 with: 2) equals: 3
]

{ #category : 'tests' }
LLVMOrcPrimitiveOverrideTest >> testUnregisterNumberedPrimitiveRejectsAnIndexOutOfRange [

	| obj |
	engine isPrimitiveOverrideSupported ifFalse: [
		self skip: 'LLVMOrcPlugin with primitive overrides is not loaded in this VM' ].
	obj := testClass new.
	engine
		installNumberedPrimitive: 580
		ir: (self addOffsetIRNamed: 'live_num_580_range' offset: 1000)
		symbol: 'live_num_580_range'
		optLevel: 2.
	{ 1 bitShift: 32. 0. -1 } do: [ :offset |
		self
			should: [ engine primitiveUnregisterNumberedPrimitive: (offset > 0 ifTrue: [ offset + 580 ] ifFalse: [ offset ]) ]
			raise: LLVMOrcError ].
	self assert: (obj numberedAdd: 10 with: 20) equals: 1030
]
