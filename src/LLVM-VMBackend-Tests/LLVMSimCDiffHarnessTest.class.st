"
Self-contained SUnit verification suite for `LLVMSimCDiffCaseBuilder`,
`LLVMSimCDiffCMockEmitter`, and `LLVMSimCDiffHarness`.
"
Class {
	#name : 'LLVMSimCDiffHarnessTest',
	#superclass : 'TestCase',
	#category : 'LLVM-VMBackend-Tests',
	#package : 'LLVM-VMBackend-Tests'
}

{ #category : 'private - fixtures' }
LLVMSimCDiffHarnessTest >> makeResLineId: caseId cont: cont freeStart: fs stack: stack temps: temps fpTemps: fp dirty: dirty atCache: ac trace: trace [

	^ String tab join: { 'RES'. caseId. cont. fs. stack. temps. fp. dirty. ac. trace }
]

{ #category : 'private - fixtures' }
LLVMSimCDiffHarnessTest >> pharoVmRepoRootOrNil [

	| val ref |
	val := OSEnvironment current at: 'PHARO_VM_REPO_ROOT' ifAbsent: [ nil ].
	(val isNil or: [ val isEmpty ]) ifTrue: [ ^ nil ].
	ref := val asFileReference.
	^ (ref exists and: [ ref isDirectory ])
		  ifTrue: [ ref ]
		  ifFalse: [ nil ]
]

{ #category : 'private - fixtures' }
LLVMSimCDiffHarnessTest >> sampleZerosTemps [

	^ ',' join: ((1 to: 32) collect: [ :i | '0' ])
]

{ #category : 'tests' }
LLVMSimCDiffHarnessTest >> test126HandlerCoverageEnforcement [

	| handlers allCases partialCases missingErrors fullVerifyErrors |
	handlers := (1 to: 126) collect: [ :i |
		            | tag |
		            tag := i printStringLength: 3 padded: true.
		            { 'bc_mock_' , tag. 'bcMock' , tag } ].
	allCases := handlers collect: [ :pair |
		            Dictionary new
			            at: #caseId put: 'case_' , pair first;
			            at: #cName put: pair first;
			            yourself ].
	self assert: (LLVMSimCDiffHarness checkHandlerCoverageOfCases: allCases againstHandlers: handlers) isEmpty.

	partialCases := allCases allButLast: 2.
	missingErrors := LLVMSimCDiffHarness
		                 checkHandlerCoverageOfCases: partialCases
		                 againstHandlers: handlers.
	self assert: missingErrors size equals: 1.
	self assert: (missingErrors first includesSubstring: '2/126 uncovered').
	self assert: (missingErrors first includesSubstring: 'bc_mock_125').
	self assert: (missingErrors first includesSubstring: 'bc_mock_126').

	fullVerifyErrors := LLVMSimCDiffHarness
		                    verifyHandlers: handlers
		                    cases: #(  )
		                    cProdResults: Dictionary new
		                    cUbsanResultsOrNil: nil
		                    stResults: Dictionary new
		                    normalizeNan: false.
	self assert: fullVerifyErrors size equals: 1.
	self assert: (fullVerifyErrors first includesSubstring: '126/126 uncovered')
]

{ #category : 'tests' }
LLVMSimCDiffHarnessTest >> testCMockEmitterCoversAll63IntrinsicsAndHandlers [

	| handlers cCode intrNames |
	intrNames := LLVMSimCDiffCMockEmitter intrinsicNames.
	self assert: intrNames size equals: 63.
	self assert: intrNames asSet size equals: 63.

	self should: [ LLVMSimCDiffCMockEmitter emitForHandlers: #(  ) ] raise: Error.

	handlers := #( #( 'bc_dup' 'bcDup' ) #( 'bc_send_add' 'bcSendAdd' ) ).
	cCode := LLVMSimCDiffCMockEmitter emitForHandlers: handlers.
	self deny: (cCode includes: Character cr).
	self assert: (cCode includesSubstring: '#include "spur64_types.h"').
	self assert: (cCode includesSubstring: '#include "vm_intrinsics.h"').
	self assert: (cCode includesSubstring: 'extern Oop bc_dup(void);').
	self assert: (cCode includesSubstring: 'extern Oop bc_send_add(void);').
	self assert: (cCode includesSubstring: '{ "bc_dup", bc_dup },').
	self assert: (cCode includesSubstring: '{ "bc_send_add", bc_send_add },').
	self assert: (cCode includesSubstring: 'calloc(513, sizeof(uint64_t))').
	self assert: (cCode includesSubstring: 'CONT_SENTINEL').
	intrNames do: [ :intr |
		self assert: (cCode includesSubstring: intr , '(') ]
]

{ #category : 'tests' }
LLVMSimCDiffHarnessTest >> testCaseSerializationAndHeaderRoundTrip [

	| hb case1 case2 text headers |
	hb := LLVMSimCDiffCaseBuilder new.
	case1 := Dictionary new
		         at: #caseId put: 'dup_0';
		         at: #cName put: 'bc_dup';
		         at: #stSel put: 'bcDup';
		         at: #mode put: 'pass1Tos1';
		         at: #receiver put: LLVMSimCDiffCaseBuilder nilObj;
		         at: #method put: 0;
		         at: #methodHeader put: 0;
		         at: #immSlot put: 0;
		         at: #immI32 put: 0;
		         at: #immI321 put: 0;
		         at: #frameHasContext put: 0;
		         at: #frameContext put: 0;
		         at: #hiddenRootsObj put: 0;
		         at: #freeStart put: LLVMSimCDiffCaseBuilder defaultFreeStart;
		         at: #scavengeThreshold put: LLVMSimCDiffCaseBuilder defaultScavengeThreshold;
		         at: #pointHeader put: LLVMSimCDiffCaseBuilder defaultPointHeader;
		         at: #bytecodeBytes put: #[ 232 200 ];
		         at: #stack put: { LLVMSimCDiffCaseBuilder smi: 42. LLVMSimCDiffCaseBuilder smi: -1 };
		         at: #temps put: (Dictionary with: 3 -> 99);
		         at: #fpTemps put: (Dictionary with: -40 -> 77);
		         at: #literals put: (Dictionary with: 1 -> 1234);
		         at: #mem64 put: hb mem64;
		         at: #mem8 put: (Dictionary with: 16r100008 -> 16rAB);
		         at: #atCache put: (Dictionary with: 5 -> 16r20);
		         yourself.
	case2 := case1 copy
		         at: #caseId put: 'jit_0';
		         at: #cName put: 'bc_jit_flush_tos';
		         at: #stSel put: 'bcJitFlushTos';
		         at: #mode put: 'pass2';
		         yourself.
	text := LLVMSimCDiffCaseBuilder serializeCasesString: { case1. case2 }.
	self assert: (text includesSubstring: 'BYTES' , String tab , 'e8c8').
	self assert: (text includesSubstring: 'STACK' , String tab , '337 -7').
	self assert: (text includesSubstring: 'TEMPS' , String tab , '3:99').
	self assert: (text includesSubstring: 'FPTEMPS' , String tab , '-40:77').
	self assert: (text includesSubstring: 'MEM8' , String tab , '100008:ab').
	self assert: (text includesSubstring: 'ATCACHE' , String tab , '5:20').

	headers := LLVMSimCDiffHarness parseCaseHeadersFromString: text.
	self assert: headers size equals: 2.
	self assert: (headers first at: #caseId) equals: 'dup_0'.
	self assert: (headers first at: #cName) equals: 'bc_dup'.
	self assert: (headers second at: #mode) equals: 'pass2'
]

{ #category : 'tests' }
LLVMSimCDiffHarnessTest >> testDesignInvariant3Detection [

	| check |
	check := [ :cName :cont :trace |
		         LLVMSimCDiffHarness
			         checkInvariant3ForCase: cName
			         result: (Dictionary new
					          at: #cont put: cont;
					          at: #trace put: trace;
					          yourself) ].
	self assert: (check value: 'bc_send_add' value: 'coldGeneric()' value: '') equals: 'empty trace'.
	self assert: (check value: 'bc_send_add' value: 'coldGeneric()' value: 'vm_stack_peek(0)->9;vm_stack_peek(1)->268435456;coldGeneric()') isNil.
	self assert: (check value: 'bc_push_new_array' value: 'coldGeneric()' value: 'vm_imm_u8(1)->130;vm_alloc_eden_try(24,0)->0;coldGeneric()') isNil.
	self assert: ((check value: 'bc_send_add' value: 'coldGeneric()' value: 'vm_stack_pop()->9;coldGeneric()') includesSubstring: 'Invariant 3 violation before coldGeneric').
	self assert: ((check value: 'bc_push_full_closure' value: 'coldMarryForClosure(1)' value: 'vm_alloc_eden_try(32,0)->1572864;coldMarryForClosure(1)') includesSubstring: 'Invariant 3 violation before coldMarryForClosure').

	self assert: (check value: 'bc_send_mul' value: 'coldFloatBox(0x7ff0000000000000)' value: 'vm_stack_peek(0)->4;vm_stack_drop(2);coldFloatBox(0x7ff0000000000000)') isNil.
	self assert: ((check value: 'bc_send_mul' value: 'coldFloatBox(0x7ff0000000000000)' value: 'coldFloatBox(0x7ff0000000000000)') includesSubstring: 'Invariant 3 violation before coldFloatBox').
	self assert: ((check value: 'bc_send_mul' value: 'coldFloatBox(0x7ff0000000000000)' value: 'vm_stack_drop(2);vm_stack_push(1);coldFloatBox(0x7ff0000000000000)') includesSubstring: 'Invariant 3 violation before coldFloatBox').

	self assert: (check value: 'bc_send_lit_0' value: 'sendSelector(268435504,0,1)' value: 'vm_imm_slot()->2;vm_read_literal(2)->268435504;sendSelector(268435504,0,1)') isNil.
	self assert: ((check value: 'bc_send_lit_0' value: 'sendSelector(268435504,0,1)' value: 'vm_set_temp(0,1);sendSelector(268435504,0,1)') includesSubstring: 'Invariant 3 violation before sendSelector').

	self assert: (check value: 'bc_fused_push_rcvr_send_pic_0' value: 'sendPic(0)' value: 'vm_get_receiver()->1048576;vm_stack_push(1048576);sendPic(0)') isNil.
	self assert: (check value: 'bc_fused_push_temp_send_pic_0' value: 'sendPic(0)' value: 'vm_imm_i32()->-40;vm_get_temp_fp_off(-40)->1048576;vm_stack_push(1048576);sendPic(0)') isNil.
	self assert: ((check value: 'bc_fused_push_rcvr_send_pic_0' value: 'sendPic(0)' value: 'vm_get_receiver()->1048576;sendPic(0)') includesSubstring: 'Invariant 3 violation in bc_fused_push_rcvr_send_pic_0').
	self assert: ((check value: 'bc_jit_send_pic_0' value: 'sendPic(0)' value: 'vm_stack_push(1);sendPic(0)') includesSubstring: 'Invariant 3 violation before sendPic')
]

{ #category : 'tests' }
LLVMSimCDiffHarnessTest >> testFull559CaseGenerationAndDeterminismFromRepoIfPresent [

	| repoRoot handlers cases1 cases2 text1 text2 |
	repoRoot := self pharoVmRepoRootOrNil.
	repoRoot ifNil: [ ^ self ].
	(repoRoot / 'smalltalksrc' / 'VMMaker' / 'LLVMIRBytecodes.class.st') exists
		ifFalse: [ ^ self ].

	handlers := LLVMSimCDiffCaseBuilder parseHandlersFromRepoRoot: repoRoot.
	self assert: handlers size equals: 126.

	cases1 := LLVMSimCDiffCaseBuilder
		          buildAllCasesForHandlers: handlers
		          seed: 1337
		          randCases: 150.
	cases2 := LLVMSimCDiffCaseBuilder
		          buildAllCasesForHandlers: handlers
		          seed: 1337
		          randCases: 150.
	self assert: cases1 size equals: 559.
	self assert: (LLVMSimCDiffHarness checkHandlerCoverageOfCases: cases1 againstHandlers: handlers) isEmpty.

	text1 := LLVMSimCDiffCaseBuilder serializeCasesString: cases1.
	text2 := LLVMSimCDiffCaseBuilder serializeCasesString: cases2.
	self assert: text1 equals: text2
]

{ #category : 'tests' }
LLVMSimCDiffHarnessTest >> testHandlerManifestSourceParser [

	| synthetic parsed missingPragmaSrc |
	synthetic := String lf join: #(
		'LLVMIRBytecodes class >> handlerManifest ['
		'	^ #('
		'		''Section 1'''
		'		#bcDup'
		'		#spur64IsPointCoord:'
		'		#bcExtNop'
		'	)'
		']'
		''
		'LLVMIRBytecodes >> bcDup ['
		'	<llvmirHandler: ''bc_dup''>'
		'	^ self vmDispatchNext: 1'
		']'
		''
		'LLVMIRBytecodes >> bcExtNop ['
		'	<llvmirHandler: ''bc_ext_nop''>'
		'	^ self vmDispatchNext: 1'
		']' ).
	parsed := LLVMSimCDiffCaseBuilder parseHandlersFromSource: synthetic expectedCount: 2.
	self assert: parsed equals: #( #( 'bc_dup' 'bcDup' ) #( 'bc_ext_nop' 'bcExtNop' ) ).

	self
		should: [ LLVMSimCDiffCaseBuilder parseHandlersFromSource: synthetic expectedCount: 126 ]
		raise: Error.

	missingPragmaSrc := synthetic copyReplaceAll: '<llvmirHandler: ''bc_ext_nop''>' with: '<returnTypeC: #Oop>'.
	self
		should: [ LLVMSimCDiffCaseBuilder parseHandlersFromSource: missingPragmaSrc expectedCount: 2 ]
		raise: Error
]

{ #category : 'tests' }
LLVMSimCDiffHarnessTest >> testHeapBuilderSpacesHeadersOverflowBytesAndAtCache [

	| hb newOop oldOop permOop ovfOop bigOop baOop hrOop acPut acGet |
	hb := LLVMSimCDiffCaseBuilder new.
	self assert: (hb mem64 at: LLVMSimCDiffCaseBuilder nilObj) equals: 1.
	self assert: (hb mem64 at: LLVMSimCDiffCaseBuilder falseObj) equals: 2.
	self assert: (hb mem64 at: LLVMSimCDiffCaseBuilder trueObj) equals: 3.

	newOop := hb buildObjClassIndex: 65 format: 1 slots: { LLVMSimCDiffCaseBuilder smi: 10 } flags: 0 space: 'new'.
	oldOop := hb buildArray: { LLVMSimCDiffCaseBuilder nilObj } flags: (1 bitShift: 29) space: 'old'.
	permOop := hb buildObjClassIndex: 65 format: 1 slots: #(  ) flags: 0 space: 'perm'.
	self assert: newOop equals: 16r00100000.
	self assert: oldOop >= 16r10001000.
	self assert: permOop equals: 16r20000000000.
	self assert: (hb mem64 at: permOop + 8) equals: 0.

	ovfOop := hb buildOverflowObjClassIndex: 51 format: 2 declaredSlots: 300 space: 'old'.
	self assert: (hb mem64 at: ovfOop - 8) equals: ((16rFF bitShift: 56) bitOr: 300).
	self assert: ((hb mem64 at: ovfOop) bitShift: -56) equals: 255.

	bigOop := hb buildArray: (Array new: 256 withAll: 1) flags: 0 space: 'old'.
	self assert: (hb mem64 at: bigOop - 8) equals: ((16rFF bitShift: 56) bitOr: 256).
	self assert: ((hb mem64 at: bigOop) bitShift: -56) equals: 255.

	baOop := hb buildBytesClassIndex: 50 data: #[ 10 20 255 ] flags: 0 space: 'new'.
	self assert: (((hb mem64 at: baOop) bitShift: -24) bitAnd: 16r1F) equals: 21.
	self assert: (hb mem8 at: baOop + 8) equals: 10.
	self assert: (hb mem8 at: baOop + 10) equals: 255.

	hrOop := hb buildHiddenRoots: (Dictionary with: 1 -> oldOop with: 1025 -> permOop).
	self assert: ((hb mem64 at: hrOop) bitShift: -56) equals: 2.

	acGet := hb makeAtCacheFor: newOop size: 4 fmt: 3 fixed: 2 isPut: 0.
	acPut := hb makeAtCacheFor: newOop size: 4 fmt: 3 fixed: 2 isPut: 1.
	self assert: acGet size equals: 4.
	self assert: acPut keys sorted first - acGet keys sorted first equals: 256.

	self should: [ hb alloc: 16r00100000 inSpace: 'new' ] raise: Error
]

{ #category : 'tests' }
LLVMSimCDiffHarnessTest >> testNanCanonicalizationAndFloatBitComparison [

	| cases lhs rhs errsStrict errsNorm infRes |
	cases := { Dictionary new
		           at: #caseId put: 'nan_box';
		           at: #cName put: 'bc_send_add';
		           yourself }.
	lhs := LLVMSimCDiffHarness parseResultsFromString: (self
			        makeResLineId: 'nan_box'
			        cont: 'coldFloatBox(0x7ff8000000000000)'
			        freeStart: '1572864'
			        stack: ''
			        temps: self sampleZerosTemps
			        fpTemps: ''
			        dirty: ''
			        atCache: ''
			        trace: 'vm_stack_drop(2);coldFloatBox(0x7ff8000000000000)').
	rhs := LLVMSimCDiffHarness parseResultsFromString: (self
			        makeResLineId: 'nan_box'
			        cont: 'coldFloatBox(0xfff8000000000001)'
			        freeStart: '1572864'
			        stack: ''
			        temps: self sampleZerosTemps
			        fpTemps: ''
			        dirty: ''
			        atCache: ''
			        trace: 'vm_stack_drop(2);coldFloatBox(0xfff8000000000001)').

	errsStrict := LLVMSimCDiffHarness
		              compareCases: cases
		              lhsLabel: 'C-O2'
		              lhsResults: lhs
		              rhsLabel: 'Smalltalk'
		              rhsResults: rhs
		              normalizeNan: false.
	self assert: errsStrict size equals: 1.
	self assert: (errsStrict first includesSubstring: 'cont:').

	errsNorm := LLVMSimCDiffHarness
		            compareCases: cases
		            lhsLabel: 'C-O2'
		            lhsResults: lhs
		            rhsLabel: 'Smalltalk'
		            rhsResults: rhs
		            normalizeNan: true.
	self assert: errsNorm isEmpty.

	"+Inf (exponent 0x7ff, mantissa 0) must NOT be treated as NaN"
	infRes := LLVMSimCDiffHarness parseResultsFromString: (self
			           makeResLineId: 'nan_box'
			           cont: 'coldFloatBox(0x7ff0000000000000)'
			           freeStart: '1572864'
			           stack: ''
			           temps: self sampleZerosTemps
			           fpTemps: ''
			           dirty: ''
			           atCache: ''
			           trace: 'vm_stack_drop(2);coldFloatBox(0x7ff0000000000000)').
	self deny: (LLVMSimCDiffHarness
			 compareCases: cases
			 lhsLabel: 'C-O2'
			 lhsResults: lhs
			 rhsLabel: 'Smalltalk'
			 rhsResults: infRes
			 normalizeNan: true) isEmpty
]

{ #category : 'tests' }
LLVMSimCDiffHarnessTest >> testResultParsingAndDiffingCatchesEveryFieldMismatch [

	| cases baseLine baseDict fieldsToMutate |
	cases := { Dictionary new
		           at: #caseId put: 'c1';
		           at: #cName put: 'bc_dup';
		           yourself }.
	baseLine := self
		            makeResLineId: 'c1'
		            cont: 'dispatchNext(1)'
		            freeStart: '1572864'
		            stack: '9,9'
		            temps: self sampleZerosTemps
		            fpTemps: '-40:9'
		            dirty: '100008:09'
		            atCache: '1:100000'
		            trace: 'vm_stack_peek(0)->9;vm_stack_push(9);dispatchNext(1)'.
	baseDict := LLVMSimCDiffHarness parseResultsFromString: baseLine.
	self assert: (LLVMSimCDiffHarness
			 compareCases: cases
			 lhsLabel: 'C-O2'
			 lhsResults: baseDict
			 rhsLabel: 'Smalltalk'
			 rhsResults: baseDict
			 normalizeNan: false) isEmpty.

	self should: [ LLVMSimCDiffHarness parseResultsFromString: 'RES	only_two' ] raise: Error.
	self should: [ LLVMSimCDiffHarness parseResultsFromString: baseLine , String lf , baseLine ] raise: Error.

	self assert: ((LLVMSimCDiffHarness
			  compareCases: cases
			  lhsLabel: 'C-O2'
			  lhsResults: Dictionary new
			  rhsLabel: 'Smalltalk'
			  rhsResults: baseDict
			  normalizeNan: false) first includesSubstring: 'missing from C-O2').

	fieldsToMutate := {
		                  { #cont. 'dispatchNext(2)'. 'cont:' }.
		                  { #freeStart. '1572872'. 'freeStart:' }.
		                  { #stack. '9,17'. 'stack:' }.
		                  { #temps. '9,' , (',' join: ((1 to: 31) collect: [ :i | '0' ])). 'temps:' }.
		                  { #fpTemps. '-40:17'. 'fpTemps:' }.
		                  { #dirtyMem. '100008:ff'. 'dirtyMem:' }.
		                  { #atCache. '1:200000'. 'atCache:' }.
		                  { #trace. 'vm_stack_peek(0)->17;vm_stack_push(17);dispatchNext(1)'. 'trace:' } }.
	fieldsToMutate do: [ :spec |
		| mutated errs |
		mutated := Dictionary with: 'c1' -> ((baseDict at: 'c1') copy
				            at: spec first put: spec second;
				            yourself).
		errs := LLVMSimCDiffHarness
			        compareCases: cases
			        lhsLabel: 'C-O2'
			        lhsResults: baseDict
			        rhsLabel: 'Smalltalk'
			        rhsResults: mutated
			        normalizeNan: false.
		self assert: errs size equals: 1.
		self assert: (errs first includesSubstring: spec third) ]
]

{ #category : 'tests' }
LLVMSimCDiffHarnessTest >> testSmallFloat64EncodingAndExponentWindowEdges [

	| posZero negZero minSf maxPosSf maxNegSf |
	posZero := LLVMSimCDiffCaseBuilder sfloatFromBits: 16r0000000000000000.
	negZero := LLVMSimCDiffCaseBuilder sfloatFromBits: 16r8000000000000000.
	self assert: posZero equals: 4.
	self assert: negZero equals: 12.
	self assert: ((LLVMSimCDiffCaseBuilder sfloat: 1.5) bitAnd: 7) equals: 4.
	self assert: ((LLVMSimCDiffCaseBuilder sfloat: -0.25) bitAnd: 7) equals: 4.

	self assert: (LLVMSimCDiffCaseBuilder sfloatFromBits: (895 bitShift: 52)) isNil.
	self assert: (LLVMSimCDiffCaseBuilder sfloatFromBits: (896 bitShift: 52)) isNil.
	minSf := LLVMSimCDiffCaseBuilder sfloatFromBits: ((896 bitShift: 52) bitOr: 1).
	maxPosSf := LLVMSimCDiffCaseBuilder sfloatFromBits: ((1151 bitShift: 52) bitOr: 16r000FFFFFFFFFFFFF).
	maxNegSf := LLVMSimCDiffCaseBuilder sfloatFromBits:
		            ((16r8000000000000000 bitOr: (1151 bitShift: 52)) bitOr: 16r000FFFFFFFFFFFFF).
	self assert: minSf notNil.
	self assert: maxPosSf notNil.
	self assert: maxNegSf notNil.
	self assert: (LLVMSimCDiffCaseBuilder sfloatFromBits: (1152 bitShift: 52)) isNil.
	self assert: (LLVMSimCDiffCaseBuilder sfloatFromBits: 16r7FF0000000000000) isNil.
	self assert: (LLVMSimCDiffCaseBuilder sfloatFromBits: 16r7FF8000000000000) isNil.
	self assert: (LLVMSimCDiffCaseBuilder sfloatFromBits: 1) isNil.
	self should: [ LLVMSimCDiffCaseBuilder sfloat: 1.0e300 ] raise: Error.

	#( 16r0000000000000000 16r8000000000000000 16r3FF8000000000000
	   16r7FF0000000000000 16rFFF0000000000000 16r7FF8000000000000
	   16r7FF0000000000001 16r0000000000000001 ) do: [ :bits |
		| f |
		f := LLVMSimCDiffCaseBuilder u64ToDouble: bits.
		self assert: (LLVMSimCDiffCaseBuilder doubleToU64: f) equals: bits ]
]

{ #category : 'tests' }
LLVMSimCDiffHarnessTest >> testSpur64SmiAndCharTagging [

	self assert: (LLVMSimCDiffCaseBuilder smi: 0) equals: 1.
	self assert: (LLVMSimCDiffCaseBuilder smi: 1) equals: 9.
	self assert: (LLVMSimCDiffCaseBuilder smi: -1) equals: -7.
	self
		assert: (LLVMSimCDiffCaseBuilder smi: LLVMSimCDiffCaseBuilder smiMax)
		equals: ((LLVMSimCDiffCaseBuilder smiMax bitShift: 3) bitOr: 1).
	self
		assert: (LLVMSimCDiffCaseBuilder smi: LLVMSimCDiffCaseBuilder smiMin)
		equals: -9223372036854775807.
	self should: [ LLVMSimCDiffCaseBuilder smi: LLVMSimCDiffCaseBuilder smiMax + 1 ] raise: Error.
	self should: [ LLVMSimCDiffCaseBuilder smi: LLVMSimCDiffCaseBuilder smiMin - 1 ] raise: Error.

	self assert: (LLVMSimCDiffCaseBuilder charOop: 0) equals: 2.
	self assert: (LLVMSimCDiffCaseBuilder charOop: 65) equals: 522.

	self assert: (LLVMSimCDiffCaseBuilder i64: 16r7FFFFFFFFFFFFFFF) equals: 16r7FFFFFFFFFFFFFFF.
	self assert: (LLVMSimCDiffCaseBuilder i64: 16r8000000000000000) equals: -9223372036854775808.
	self assert: (LLVMSimCDiffCaseBuilder i64: 16rFFFFFFFFFFFFFFFF) equals: -1.
	self assert: (LLVMSimCDiffCaseBuilder u64: -1) equals: 16rFFFFFFFFFFFFFFFF
]
