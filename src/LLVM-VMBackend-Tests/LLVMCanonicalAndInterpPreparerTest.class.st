"
Self-contained SUnit verification suite for `LLVMCanonicalModule` and `LLVMInterpPreparer`,
plus conditional full-file parity tests when `PHARO_VM_REPO_ROOT` points to a `pharo-vm`
checkout with generated `canonical.ll` / `interp.c`.
"
Class {
	#name : 'LLVMCanonicalAndInterpPreparerTest',
	#superclass : 'TestCase',
	#category : 'LLVM-VMBackend-Tests',
	#package : 'LLVM-VMBackend-Tests'
}

{ #category : 'private - fixtures' }
LLVMCanonicalAndInterpPreparerTest >> findExistingRelativePath: candidatePaths in: rootDir [

	candidatePaths do: [ :rel |
		| ref |
		ref := rootDir resolveString: rel.
		ref exists ifTrue: [ ^ ref ] ].
	^ nil
]

{ #category : 'private - fixtures' }
LLVMCanonicalAndInterpPreparerTest >> joinLines: anArrayOfLines [

	^ String lf join: anArrayOfLines
]

{ #category : 'private - fixtures' }
LLVMCanonicalAndInterpPreparerTest >> pharoVmRepoRootOrNil [

	| val ref |
	val := OSEnvironment current at: 'PHARO_VM_REPO_ROOT' ifAbsent: [ nil ].
	(val isNil or: [ val isEmpty ]) ifTrue: [ ^ nil ].
	ref := val asFileReference.
	^ (ref exists and: [ ref isDirectory ])
		  ifTrue: [ ref ]
		  ifFalse: [ nil ]
]

{ #category : 'private - fixtures' }
LLVMCanonicalAndInterpPreparerTest >> syntheticCanonicalIr [

	^ self joinLines: #(
		  '; ModuleID = ''bytecodes.c'''
		  'target triple = "x86_64-pc-linux-gnu"'
		  ''
		  'declare { i64, i1 } @llvm.sadd.with.overflow.i64(i64, i64) #1'
		  'declare { i64, i1 } @llvm.sadd.with.overflow.i64(i64, i64) #1'
		  'declare noundef i64 @llvm.fshl.i64(i64 noundef, i64 noundef, i64 noundef) #2'
		  'declare void @vm_stack_push(i64)'
		  ''
		  'define dso_local void @bc_push_zero(i32 noundef %0) local_unnamed_addr #0 {'
		  '  tail call void @vm_stack_push(i64 noundef 1)'
		  '  tail call void @vm_dispatch_next(i64 noundef 1)'
		  '  ret void'
		  '}'
		  ''
		  'define dso_local void @bc_send_add(i32 noundef %0) local_unnamed_addr #0 {'
		  '  %2 = tail call i64 @vm_stack_pop() #3'
		  '  %3 = tail call i64 @vm_stack_top() #3, !tbaa !10'
		  '  %4 = and i64 %2, %3 ; tag check'
		  '  %5 = and i64 %4, 1'
		  '  %6 = icmp eq i64 %5, 0'
		  '  br i1 %6, label %slow.path, label %fast.smi, !prof !1, !llvm.loop !11'
		  ''
		  'fast.smi:                                         ; preds = %0'
		  '  tail call void @vm_stack_replace_top(i64 noundef %3)'
		  '  br label %done.dispatch'
		  ''
		  'done.dispatch:                                    ; preds = %fast.smi'
		  '  tail call void @vm_dispatch_next(i64 noundef 1)'
		  '  ret void'
		  ''
		  'slow.path:                                        ; preds = %0'
		  '  switch i64 %5, label %sw.default ['
		  '    i64 0, label %sw.zero'
		  '    i64 2, label %sw.two'
		  '  ]'
		  ''
		  'sw.zero:'
		  '  tail call void @vm_stack_drop(i32 noundef 1)'
		  '  tail call void @vm_cold_generic()'
		  '  ret void'
		  ''
		  'sw.two:'
		  '  tail call void @vm_stack_flush()'
		  '  tail call void @vm_cold_generic()'
		  '  ret void'
		  ''
		  'sw.default:'
		  '  tail call void @vm_cold_generic()'
		  '  ret void'
		  '}'
		  ''
		  '!0 = !{!"branch_weights", i32 2000, i32 1}'
		  '!1 = !{!"branch_weights", !"expected", i32 1, i32 2000}'
		  '!2 = !{!"branch_weights", i32 -1, i32 10}'
		  '!3 = !{!"branch_weights", i32 10, i32 20, i32 30}' )
]

{ #category : 'private - fixtures' }
LLVMCanonicalAndInterpPreparerTest >> syntheticInterpSource [

	^ self joinLines: #(
		  '/* Automatically generated synthetic interp.c fixture */'
		  '#define MethodCacheEntries 0x400'
		  '#define MethodCacheSelector 1'
		  '#define MethodCacheEntrySize 4'
		  '#define MethodCacheMask 0xFFC'
		  '#define MethodCacheSize 4096'
		  '#define AtCacheMask 0x1C'
		  '#define AtCacheFmt 3'
		  '#define AtPutBase 32'
		  '#define AtCacheTotalSize 64'
		  '_iss sqIntptr_t methodCache[MethodCacheSize + 1];'
		  ''
		  'sqInt'
		  'interpret(void)'
		  '{'
		  '	currentBytecode = byteAtPointer(++local_instructionPointer);'
		  '	/* end fetchByte */'
		  '	/* end fetchNextBytecode */'
		  '	while (1) {'
		  '		switch (currentBytecode) {'
		  '		case 112:'
		  '			_atIx = (((usqInt) _rcvr ) >> 1) & AtCacheMask;'
		  '			break;'
		  '		case 113:'
		  '			_atIx = (((usqInt) _rcvr ) >> 1) & AtCacheMask;'
		  '			{'
		  '				/* end commonVariable:at:put:cacheIndex: */'
		  '							}'
		  '							if (!GIV(primFailCode)) {'
		  '								localSP += 1;'
		  '							}'
		  '			break;'
		  '		case 224:'
		  '			VM_LABEL(extABytecode);'
		  '			extA = (extA << 8) + byteAtPointer(++local_instructionPointer);'
		  '			break;'
		  '			case 225:'
		  '			VM_LABEL(extBBytecode);'
		  '			extB = (extB << 8) + byteAtPointer(++local_instructionPointer);'
		  '			break;'
		  '			case 226:'
		  '			VM_LABEL(commonSendOrdinary);'
		  '	/* end findNewMethodInClassTag:ifFound: */'
		  '			if (primitiveFunctionPointer != 0) {'
		  '				return 0;'
		  '			}'
		  '			/* begin activateNewMethod */'
		  '			activateNewMethod();'
		  '			break;'
		  '		case 227:'
		  '			VM_LABEL(commonReturn);'
		  '			break;'
		  '		}'
		  '	}'
		  '	local_instructionPointer -= 1;'
		  '	return 0;'
		  '}'
		  ''
		  'static void'
		  'addNewMethodToCache(sqInt _classObj)'
		  '{'
		  '	sqInt _hash = GIV(messageSelector) ^ ((sqInt) (((usqInt) _classTag ) << 2) );'
		  '	if (_probe == 0) {'
		  '		GIV(methodCache)[_probe + MethodCachePrimFunction] = ((sqIntptr_t) primitiveFunctionPointer );'
		  '	} else {'
		  '			GIV(methodCache)[_probe + MethodCachePrimFunction] = ((sqIntptr_t) primitiveFunctionPointer );'
		  '	}'
		  '}'
		  ''
		  'static sqInt'
		  'lookupInMethodCacheSel(sqInt _selector, sqInt _classTag)'
		  '{'
		  '	sqInt _h1 = _selector ^ ((sqInt) (((usqInt) _classTag ) << 2) );'
		  '	sqInt _h2 = _selector ^ ((sqInt) (((usqInt) _classTag ) << 2) );'
		  '	return _h1 + _h2;'
		  '}'
		  ''
		  'static void'
		  'flushMethodCache(void)'
		  '{'
		  '	/* end flushMethodCache */'
		  '}'
		  ''
		  'static void'
		  'fullGC(void)'
		  '{'
		  '	/* end flushMethodCache */'
		  '}'
		  ''
		  'static void'
		  'forgetFreedClassIndices(void)'
		  '{'
		  '	/* end flushMethodCache */'
		  '}'
		  ''
		  'static void'
		  'scavengeLoop(void)'
		  '{'
		  '		/* end flushMethodCacheFrom:to: */'
		  '}'
		  ''
		  'static void'
		  'flushMethodCacheForMethod(sqInt _oldMethod)'
		  '{'
		  '	/* end flushMethodCacheForMethod: */'
		  '}'
		  ''
		  'static void'
		  'primitiveFlushCacheBySelector(void)'
		  '{'
		  '	sqInt _selector = GIV(stackTop);'
		  '}'
		  ''
		  'static void'
		  'postBecomeAction(sqInt _theBecomeEffectsFlags)'
		  '{'
		  '	if (_theBecomeEffectsFlags != 0) {'
		  '		if (_theBecomeEffectsFlags & 2) {'
		  '			/* end flushBecommedClassesInMethodCache */'
		  '		}'
		  '	}'
		  '}'
		  ''
		  'static void'
		  'primitiveObjectAtPut(void)'
		  '{'
		  '	sqInt _index = 1;'
		  '}'
		  ''
		  'static void'
		  'primitiveAtPut(void)'
		  '{'
		  '	{'
		  '		/* end stObject:at:put: */'
		  '	}'
		  '	if (!GIV(primFailCode)) {'
		  '		pop(2);'
		  '	}'
		  '}'
		  ''
		  'static void'
		  'primitiveStringAtPut(void)'
		  '{'
		  '	if (!GIV(primFailCode)) {'
		  '		/* begin pop:thenPush: */'
		  '		pop(2);'
		  '	}'
		  '}'
		  ''
		  'static void'
		  'voidVMStateForSnapshotFlushingExternalPrimitivesIf(sqInt _flushExt)'
		  '{'
		  '	_activeContext = divorceAllFrames();'
		  '}'
		  ''
		  'void'
		  'setDesiredStackPageBytes(sqInt _desiredBytes)'
		  '{'
		  '	GIV(desiredStackPageBytes) = _desiredBytes;'
		  '}'
		  ''
		  'static void'
		  'primitiveStringCompareWith(void)'
		  '{'
		  '	if (_order == null) {'
		  '		/* begin rawCompare:length:with:length:accessBlock: */'
		  '		_min = ((_strLength1 < _strLength2) ? _strLength1 : _strLength2);'
		  '		for (_i = 0; _i < _min; _i += 1) {'
		  '			{'
		  '				_c1 = byteAt((_string1 + BaseHeaderSize) + _i);'
		  '			}'
		  '			{'
		  '				_c2 = byteAt((_string2 + BaseHeaderSize) + _i);'
		  '			}'
		  '			if (!(_c1 == _c2)) {'
		  '				_result = _c1 - _c2;'
		  '				goto l5;'
		  '			}'
		  '		}'
		  '		_result = _strLength1 - _strLength2;'
		  '		l5:'
		  '		;'
		  '		/* end rawCompare:length:with:length:accessBlock: */'
		  '	} else {'
		  '		/* begin rawCompare:length:with:length:accessBlock: */'
		  '		_min2 = ((_strLength1 < _strLength2) ? _strLength1 : _strLength2);'
		  '		for (_i2 = 0; _i2 < _min2; _i2 += 1) {'
		  '			{'
		  '				/* begin fetchByte:ofObject: */'
		  '				_c12 = byteAt((_order + BaseHeaderSize) + (byteAt((_string1 + BaseHeaderSize) + _i2)));'
		  '				/* end fetchByte:ofObject: */'
		  '			}'
		  '			{'
		  '				/* begin fetchByte:ofObject: */'
		  '				_c22 = byteAt((_order + BaseHeaderSize) + (byteAt((_string2 + BaseHeaderSize) + _i2)));'
		  '				/* end fetchByte:ofObject: */'
		  '			}'
		  '			if (!(_c12 == _c22)) {'
		  '				_result = _c12 - _c22;'
		  '				goto l7;'
		  '			}'
		  '		}'
		  '		_result = _strLength1 - _strLength2;'
		  '		l7:'
		  '		;'
		  '		/* end rawCompare:length:with:length:accessBlock: */'
		  '	}'
		  '}'
		  ''
		  'static void'
		  'primitiveCompareBytes(void)'
		  '{'
		  '	_result = memcmp(firstIndexableField(_arg1), firstIndexableField(_arg2), _len1);'
		  '}'
		  ''
		  'static void'
		  'primitiveStringReplace(void)'
		  '{'
		  '		_srcDelta = _replStart - _start;'
		  '		if (_arrayFmt >= (firstShortFormat())) {'
		  '			if (_arrayFmt >= (firstByteFormat())) {'
		  '				for (_i = _start - 1; _i < _stop; _i += 1) {'
		  '					/* begin storeByte:ofObject:withValue: */'
		  '					byteAtput((_array + BaseHeaderSize) + _i, byteAt((_repl + BaseHeaderSize) + (_srcDelta + _i)));'
		  '					/* end storeByte:ofObject:withValue: */'
		  '				}'
		  '			}'
		  ' else {'
		  '				for (_i = _start - 1; _i < _stop; _i += 1) {'
		  '					/* begin storeShort16:ofObject:withValue: */'
		  '					shortAtput((_array + BaseHeaderSize) + ((sqInt) (((usqInt) _i ) << 1) ), shortAt((_repl + BaseHeaderSize) + ((sqInt) (((usqInt) (_srcDelta + _i) ) << 1) )));'
		  '					/* end storeShort16:ofObject:withValue: */'
		  '				}'
		  '			}'
		  '		}'
		  ' else {'
		  '			if (_arrayFmt >= (firstLongFormat())) {'
		  '				for (_i = _start - 1; _i < _stop; _i += 1) {'
		  '					/* begin storeLong32:ofObject:withValue: */'
		  '					uint32AtPointerput((_array + BaseHeaderSize) + ((sqInt) (((usqInt) _i ) << 2) ), long32At((_repl + BaseHeaderSize) + ((sqInt) (((usqInt) (_srcDelta + _i) ) << 2) )));'
		  '					/* end storeLong32:ofObject:withValue: */'
		  '				}'
		  '			}'
		  ' else {'
		  '				for (_i = _start - 1; _i < _stop; _i += 1) {'
		  '					/* begin storeLong64:ofObject:withValue: */'
		  '					long64Atput((_array + BaseHeaderSize) + ((sqInt) (((usqInt) _i ) << 3) ), long64At((_repl + BaseHeaderSize) + ((sqInt) (((usqInt) (_srcDelta + _i) ) << 3) )));'
		  '					/* end storeLong64:ofObject:withValue: */'
		  '				}'
		  '			}'
		  '		}'
		  '}'
		  ''
		  'static void'
		  'primitiveExternalCall(void)'
		  '{'
		  '	_addr = ioLoadExternalFunctionOfLengthFromModuleOfLengthAccessorDepthInto(_functionName + BaseHeaderSize, _functionLength, _moduleName + BaseHeaderSize, _moduleLength, &_accessorDepth);'
		  '}'
		  ''
		  'static void'
		  'primitiveDoNamedPrimitiveWithArgs(void)'
		  '{'
		  '	_addr = ioLoadExternalFunctionOfLengthFromModuleOfLengthAccessorDepthInto(_functionName + BaseHeaderSize, _functionLength, _moduleName + BaseHeaderSize, _moduleLength, &GIV(metaAccessorDepth));'
		  '}'
		  '' )
]

{ #category : 'tests - canonical' }
LLVMCanonicalAndInterpPreparerTest >> testBlockSuccessorsConditionalUnconditionalSwitchAndTerminating [

	| mod termSet addFn map s0 sFast sDone sSlow sZero |
	mod := LLVMCanonicalModule fromString: self syntheticCanonicalIr.
	termSet := LLVMHotStateOffsets pass1TerminatingIntrinsics.
	addFn := mod functionNamed: 'bc_send_add'.
	map := addFn blockMap.

	s0 := LLVMCanonicalModule
		      blockSuccessorsForLines: (map at: '0') lines
		      terminatingSet: termSet.
	self deny: (s0 at: 1).
	self assert: (s0 at: 2) equals: #( 'slow.path' 'fast.smi' ).

	sFast := LLVMCanonicalModule
		         blockSuccessorsForLines: (map at: 'fast.smi') lines
		         terminatingSet: termSet.
	self deny: (sFast at: 1).
	self assert: (sFast at: 2) equals: #( 'done.dispatch' ).

	sDone := LLVMCanonicalModule
		         blockSuccessorsForLines: (map at: 'done.dispatch') lines
		         terminatingSet: termSet.
	self assert: (sDone at: 1).
	self assert: (sDone at: 2) isEmpty.

	sSlow := LLVMCanonicalModule
		         blockSuccessorsForLines: (map at: 'slow.path') lines
		         terminatingSet: termSet.
	self deny: (sSlow at: 1).
	self assert: (sSlow at: 2) equals: #( 'sw.default' 'sw.zero' 'sw.two' ).

	sZero := LLVMCanonicalModule
		         blockSuccessorsForLines: (map at: 'sw.zero') lines
		         terminatingSet: termSet.
	self assert: (sZero at: 1).
	self assert: (sZero at: 2) isEmpty
]

{ #category : 'tests - canonical' }
LLVMCanonicalAndInterpPreparerTest >> testCleanIrLineRemapsProfStripsMetadataAndPrefixesIdentifiers [

	| profMap cleaned1 cleaned2 cleaned3 |
	profMap := Dictionary new
		           at: '!1' put: '!1';
		           yourself.
	cleaned1 := LLVMCanonicalModule
		            cleanIrLine:
		            '  br i1 %6, label %slow.path, label %fast.smi, !prof !1, !llvm.loop !11 ; branch'
		            prefix: 'h_96_s1_'
		            profMap: profMap.
	self
		assert: cleaned1
		equals: '  br i1 %h_96_s1_6, label %h_96_s1_slow.path, label %h_96_s1_fast.smi, !prof !1'.

	cleaned2 := LLVMCanonicalModule
		            cleanIrLine:
		            '  %3 = tail call i64 @llvm.fshl.i64(i64 %a_1, i64 %2, i64 8) #3, !tbaa !10, !range !12'
		            prefix: 'p_'
		            profMap: profMap.
	self
		assert: cleaned2
		equals: '  %p_3 = tail call i64 @llvm.fshl.i64(i64 %p_a_1, i64 %p_2, i64 8)'.

	cleaned3 := LLVMCanonicalModule
		            cleanIrLine:
		            '  br i1 %cond, label %a, label %b, !prof !99'
		            prefix: 'p_'
		            profMap: profMap.
	self
		assert: cleaned3
		equals: '  br i1 %p_cond, label %p_a, label %p_b, !prof !0'
]

{ #category : 'tests - preparer errors' }
LLVMCanonicalAndInterpPreparerTest >> testHookFlushMethodCacheSignalsErrorOnMissingGcOrNonGcSites [

	| missingFullGc duplicateForget noNonGc |
	missingFullGc := self syntheticInterpSource
		                 copyReplaceAll: (self joinLines: #(
					                  'fullGC(void)'
					                  '{'
					                  '	/* end flushMethodCache */' ))
		                 with: (self joinLines: #( 'fullGC(void)' '{' )).
	self
		should: [
			LLVMInterpPreparer
				prepareInterpSource: missingFullGc
				bridgeDir: '/bridge'
				withJIT: false
				withAOT: false ]
		raise: Error.

	duplicateForget := self syntheticInterpSource
		                   copyReplaceAll: (self joinLines: #(
					                    'forgetFreedClassIndices(void)'
					                    '{'
					                    '	/* end flushMethodCache */' ))
		                   with: (self joinLines: #(
					                    'forgetFreedClassIndices(void)'
					                    '{'
					                    '	/* end flushMethodCache */'
					                    '	/* end flushMethodCache */' )).
	self
		should: [
			LLVMInterpPreparer
				prepareInterpSource: duplicateForget
				bridgeDir: '/bridge'
				withJIT: true
				withAOT: false ]
		raise: Error.

	noNonGc := self syntheticInterpSource
		           copyReplaceAll: (self joinLines: #(
					            'flushMethodCache(void)'
					            '{'
					            '	/* end flushMethodCache */' ))
		           with: (self joinLines: #( 'flushMethodCache(void)' '{' )).
	self
		should: [
			LLVMInterpPreparer
				prepareInterpSource: noNonGc
				bridgeDir: '/bridge'
				withJIT: false
				withAOT: true ]
		raise: Error
]

{ #category : 'tests - canonical' }
LLVMCanonicalAndInterpPreparerTest >> testHotStateOffsetsAndTempNameGenerator [

	| table tg lines v |
	table := LLVMHotStateOffsets opcodeTable.
	self assert: (table at: 0) equals: #( 'bc_push_ivar' 0 ).
	self assert: (table at: 80) equals: #( 'bc_push_zero' 0 ).
	self assert: (table at: 96) equals: #( 'bc_send_add' 0 ).
	self assert: (table at: 115) equals: #( 'bc_send_special' 19 ).
	self assert: (table at: 253) equals: #( 'bc_pop_store_remote_temp' 0 ).
	self assert: (table includesKey: 224) not.
	self assert: LLVMHotStateOffsets pass1TerminatingIntrinsics size equals: 17.
	self assert: LLVMHotStateOffsets pass2TerminatingIntrinsics size equals: 20.
	self assert: (LLVMHotStateOffsets fpOffTag: 24) equals: 'p24'.
	self assert: (LLVMHotStateOffsets fpOffTag: -48) equals: 'm48'.

	tg := LLVMTempNameGenerator prefix: 'h_0_s0_'.
	self assert: tg next equals: '%h_0_s0_t1'.
	self assert: (tg label: 'bb') equals: 'h_0_s0_bb2'.
	lines := OrderedCollection new.
	v := tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offTrue into: lines.
	self assert: v equals: '%h_0_s0_vmv4'.
	self assert: lines size equals: 2.
	self assert: (lines first includesSubstring: 'i64 8')
]

{ #category : 'tests - canonical' }
LLVMCanonicalAndInterpPreparerTest >> testParseCallRetCallVoidAndArgs [

	| mr mv |
	mr := LLVMCanonicalModule parseCallRetLine:
		      '  %12 = tail call noundef zeroext i1 @vm_send_pic(i64 noundef %rcvr, i32 noundef 2) #4'.
	self assert: mr equals: #( '%12' 'i1' 'vm_send_pic' 'i64 noundef %rcvr, i32 noundef 2' ).
	self
		assert: (LLVMCanonicalModule parseArgs: (mr at: 4))
		equals: #( '%rcvr' '2' ).

	mv := LLVMCanonicalModule parseCallVoidLine:
		      '  musttail call void @vm_cold_generic() ; exit'.
	self assert: mv equals: #( 'vm_cold_generic' '' ).
	self assert: (LLVMCanonicalModule parseArgs: (mv at: 2)) isEmpty.

	self assert: (LLVMCanonicalModule parseCallRetLine: '  %1 = add i64 %a, 1') isNil.
	self assert: (LLVMCanonicalModule parseCallVoidLine: '  call i64 @vm_stack_pop()') isNil
]

{ #category : 'tests - canonical' }
LLVMCanonicalAndInterpPreparerTest >> testParseSyntheticCanonicalModule [

	| mod pushZero sendAdd |
	mod := LLVMCanonicalModule fromString: self syntheticCanonicalIr.
	self assert: mod functions size equals: 2.
	self assert: mod llvmDecls asArray equals: #(
			'declare { i64, i1 } @llvm.sadd.with.overflow.i64(i64, i64)'
			'declare noundef i64 @llvm.fshl.i64(i64 noundef, i64 noundef, i64 noundef)' ).
	self assert: (mod profMap at: '!0') equals: '!0'.
	self assert: (mod profMap at: '!1') equals: '!1'.
	"i32 -1 bitcast to uint32 (0xFFFFFFFF) >= 10 -> !0"
	self assert: (mod profMap at: '!2') equals: '!0'.
	"3-way switch branch_weights must not be added to binary profMap"
	self deny: (mod profMap includesKey: '!3').

	pushZero := mod functionNamed: 'bc_push_zero'.
	self assert: pushZero blocks size equals: 1.
	self assert: pushZero blocks first label equals: '0'.
	self assert: pushZero blocks first lines size equals: 3.

	sendAdd := mod functionNamed: 'bc_send_add'.
	self
		assert: (sendAdd blocks collect: [ :b | b label ])
		equals: #( '0' 'fast.smi' 'done.dispatch' 'slow.path' 'sw.zero' 'sw.two' 'sw.default' )
]

{ #category : 'tests - preparer' }
LLVMCanonicalAndInterpPreparerTest >> testPrepareInterpFileWritesUtf8LfAndPreservesUnchangedFile [

	| dir inFile outFile crlfIn crlfOut bytes1 mtime1 |
	dir := FileLocator temp / ('llvm_interp_prep_test_' , UUID new asString36).
	dir ensureCreateDirectory.
	[
		inFile := dir / 'interp.c'.
		outFile := dir / 'interp_llvmir.c'.
		inFile binaryWriteStreamDo: [ :s | s nextPutAll: self syntheticInterpSource utf8Encoded ].
		LLVMInterpPreparer
			prepareInterpFile: inFile
			to: outFile
			bridgeDir: '/opt/llvmir/src'
			withJIT: true
			withAOT: true.
		self assert: outFile exists.
		bytes1 := outFile binaryReadStreamDo: [ :s | s contents ].
		self deny: (bytes1 includes: 13).
		mtime1 := outFile modificationTime.

		"Second identical invocation is a no-op and preserves file contents & mtime"
		LLVMInterpPreparer
			prepareInterpFile: inFile
			to: outFile
			bridgeDir: '/opt/llvmir/src'
			withJIT: true
			withAOT: true.
		self assert: outFile modificationTime equals: mtime1.

		"CRLF input normalizes deterministically to identical UTF-8 LF output"
		crlfIn := dir / 'interp_crlf.c'.
		crlfOut := dir / 'interp_crlf_out.c'.
		crlfIn binaryWriteStreamDo: [ :s |
			s nextPutAll: (self syntheticInterpSource copyReplaceAll: String lf with: String crlf) utf8Encoded ].
		LLVMInterpPreparer
			prepareInterpFile: crlfIn
			to: crlfOut
			bridgeDir: '/opt/llvmir/src'
			withJIT: true
			withAOT: true.
		self
			assert: (crlfOut binaryReadStreamDo: [ :s | s contents ])
			equals: bytes1 ]
		ensure: [ dir ensureDeleteAll ]
]

{ #category : 'tests - preparer' }
LLVMCanonicalAndInterpPreparerTest >> testPrepareSyntheticInterpAotOnly [

	| out |
	out := LLVMInterpPreparer
		       prepareInterpSource: self syntheticInterpSource
		       bridgeDir: '/vm/llvmir'
		       withJIT: false
		       withAOT: true.
	self assert: (out includesSubstring: 'llvmir_aot_invalidate_all();').
	self assert: (out includesSubstring: 'llvmir_aot_clear_ksel();').
	self assert: (out includesSubstring: 'llvmir_aot_flush_method(_oldMethod);').
	self assert: (out includesSubstring: 'llvmir_aot_flush_selector();').
	self assert: (out includesSubstring:
			 'if (_index == 1 && llvmir_aot_is_seen_or_old((Oop)_thisReceiver)) llvmirRefillMethodCache();').
	self
		assert: (LLVMInterpPreparer
				 countOccurrencesOf: 'llvmir_aot_flush_method(_rcvr);'
				 in: out)
		equals: 3.
	"setDesiredStackPageBytes 7168 override is JIT-only"
	self assert: (out includesSubstring: 'GIV(desiredStackPageBytes) = _desiredBytes;').
	self deny: (out includesSubstring: 'llvmir_jit_')
]

{ #category : 'tests - preparer' }
LLVMCanonicalAndInterpPreparerTest >> testPrepareSyntheticInterpJitAndAot [

	| out |
	out := LLVMInterpPreparer
		       prepareInterpSource: self syntheticInterpSource
		       bridgeDir: '/vm/llvmir'
		       withJIT: true
		       withAOT: true.
	self
		assert: (LLVMInterpPreparer
				 countOccurrencesOf: 'llvmir_jit_flush_all_gc(); llvmir_aot_clear_ksel();'
				 in: out)
		equals: 2.
	self assert: (out includesSubstring: (self joinLines: #(
				 'llvmir_aot_clear_ksel();'
				 '	if (_theBecomeEffectsFlags != 0) {'
				 '		llvmir_clean_closure_invalidate(1);'
				 '		if (_theBecomeEffectsFlags & ~(BecamePointerObjectFlag | OldBecameNewFlag))'
				 '			llvmir_jit_flush_all();'
				 '		else'
				 '			llvmir_jit_flush_plain_become();' ))).
	self assert: (out includesSubstring:
			 'if (_index == 1 && (llvmir_jit_maybe_seen((Oop)_thisReceiver) || llvmir_aot_is_seen_or_old((Oop)_thisReceiver))) llvmirRefillMethodCache();').
	self assert: (out includesSubstring: 'llvmir_jit_flush_method_on_write(_thisReceiver);').
	self assert: (out includesSubstring: 'llvmir_aot_flush_method(_thisReceiver);')
]

{ #category : 'tests - preparer' }
LLVMCanonicalAndInterpPreparerTest >> testPrepareSyntheticInterpJitOnly [

	| out |
	out := LLVMInterpPreparer
		       prepareInterpSource: self syntheticInterpSource
		       bridgeDir: '/vm/llvmir'
		       withJIT: true
		       withAOT: false.
	self
		assert: (LLVMInterpPreparer countOccurrencesOf: 'llvmir_jit_flush_all_gc();' in: out)
		equals: 2.
	self deny: (out includesSubstring: 'llvmir_aot_').
	self assert: (out includesSubstring: 'llvmir_jit_on_scavenge();').
	self assert: (out includesSubstring: 'llvmir_jit_flush_method(_oldMethod);').
	self assert: (out includesSubstring: 'llvmir_jit_flush_selector(_selector);').
	self assert: (out includesSubstring: (self joinLines: #(
				 'if (_theBecomeEffectsFlags != 0) {'
				 '		llvmir_clean_closure_invalidate(1);'
				 '		if (_theBecomeEffectsFlags & ~(BecamePointerObjectFlag | OldBecameNewFlag))'
				 '			llvmir_jit_flush_all();'
				 '		else'
				 '			llvmir_jit_flush_plain_become();' ))).
	self
		assert: (LLVMInterpPreparer
				 countOccurrencesOf: 'llvmir_jit_flush_method_on_write(_rcvr);'
				 in: out)
		equals: 3.
	self assert: (out includesSubstring:
			 'GIV(desiredStackPageBytes) = (_desiredBytes == 0) ? 7168 : _desiredBytes;').
	self assert: (out includesSubstring:
			 'if (_index == 1 && llvmir_jit_maybe_seen((Oop)_thisReceiver)) llvmirRefillMethodCache();')
]

{ #category : 'tests - preparer' }
LLVMCanonicalAndInterpPreparerTest >> testPrepareSyntheticInterpPass1Only [

	| out |
	out := LLVMInterpPreparer
		       prepareInterpSource: self syntheticInterpSource
		       bridgeDir: '/vm/llvmir'
		       withJIT: false
		       withAOT: false.
	self deny: (out includes: Character cr).
	self assert: (out includesSubstring: (self joinLines: #(
				 '#include "/vm/llvmir/runtime_bridge.inc"'
				 'static __attribute__((noinline)) sqInt'
				 'interpretGeneric(sqInt hotEntry, sqInt hotArg)' ))).
	self assert: (out includesSubstring: '#define MethodCacheEntries 0x1000').
	self assert: (out includesSubstring: '#define MethodCacheEntrySize 8').
	self assert: (out includesSubstring: '#define MethodCacheMask 0x7ff8').
	self assert: (out includesSubstring: '#define MethodCacheSize 32768').
	self assert: (out includesSubstring: '__attribute__((aligned(64))) _iss sqIntptr_t methodCache[').
	self assert: (out includesSubstring: '#define AtCacheMask 0xfc').
	self assert: (out includesSubstring: '#define AtPutBase 256').
	self assert: (out includesSubstring: '#define AtCacheTotalSize 512').
	self assert: (out includesSubstring: '#define LLVMIR_ATIX(r) ((((usqInt)(r)) >> 1) & AtCacheMask)').
	self assert: (out includesSubstring: '#define LLVMIR_MCHASH(s, t) ((uint32_t)(s) ^ ((uint32_t)(t) << 3))').
	self
		assert: (LLVMInterpPreparer countOccurrencesOf: 'LLVMIR_ATIX(_rcvr)' in: out)
		equals: 2.
	self
		assert: (LLVMInterpPreparer countOccurrencesOf: 'LLVMIR_MCHASH(' in: out)
		equals: 4.
	self
		assert: (LLVMInterpPreparer countOccurrencesOf: 'goto llvmirGenericExt;' in: out)
		equals: 2.
	self assert: (out includesSubstring: 'llvmirExecuteNewMethod:').
	self assert: (out includesSubstring: 'llvmirActivateNewMethod:').
	self
		assert: (LLVMInterpPreparer
				 countOccurrencesOf: 'llvmirFillMethodCacheEntry(&GIV(methodCache)[_probe], GIV(newMethod));'
				 in: out)
		equals: 2.
	"GC sites in pure Pass 1 leave flushMethodCache unhooked while non-GC flushMethodCache, flushMethodCacheForMethod, and primitiveFlushCacheBySelector invalidate(0)"
	self assert: (out includesSubstring: (self joinLines: #(
				 'fullGC(void)'
				 '{'
				 '	/* end flushMethodCache */'
				 '}' ))).
	self
		assert: (LLVMInterpPreparer countOccurrencesOf: 'llvmir_clean_closure_invalidate(0);' in: out)
		equals: 3.
	self
		assert: (LLVMInterpPreparer countOccurrencesOf: 'llvmir_clean_closure_invalidate(1);' in: out)
		equals: 2.
	self assert: (out includesSubstring: 'llvmir_simd_compare_bytes_collated(').
	self assert: (out includesSubstring: 'llvmir_simd_bytes_equal(').
	self assert: (out includesSubstring: 'llvmir_simd_copy_bytes_fwd(').
	self
		assert: (LLVMInterpPreparer countOccurrencesOf: 'llvmir_simd_resolve_named_prim(' in: out)
		equals: 2.
	self deny: (out includesSubstring: 'llvmir_jit_').
	self deny: (out includesSubstring: 'llvmir_aot_')
]

{ #category : 'tests - real repo parity' }
LLVMCanonicalAndInterpPreparerTest >> testRealCanonicalLlFull126HandlerParseIfAvailable [

	| repo canonFile mod termSet |
	repo := self pharoVmRepoRootOrNil.
	repo ifNil: [ ^ self ].
	canonFile := self
		             findExistingRelativePath: #(
				             'build/stack-llvm-jit-aot/llvmir/canonical.ll'
				             'build/llvmir/canonical.ll'
				             'build-wasm/cmake/llvmir/canonical.ll' )
		             in: repo.
	canonFile ifNil: [ ^ self ].

	mod := LLVMCanonicalModule fromFile: canonFile.
	self assert: mod functions size equals: 126.
	self assert: mod profMap isNotEmpty.
	self assert: mod llvmDecls isNotEmpty.
	LLVMHotStateOffsets opcodeTable values do: [ :pair |
		self assert: (mod functions includesKey: (pair at: 1)) ].

	termSet := LLVMHotStateOffsets pass2TerminatingIntrinsics.
	mod functions values do: [ :cf |
		| bmap |
		bmap := cf blockMap.
		self assert: cf blocks isNotEmpty.
		cf blocks do: [ :blk |
			| succPair |
			succPair := LLVMCanonicalModule
				            blockSuccessorsForLines: blk lines
				            terminatingSet: termSet.
			(succPair at: 1)
				ifTrue: [ self assert: (succPair at: 2) isEmpty ]
				ifFalse: [
					(succPair at: 2) isEmpty
						ifTrue: [
							| lastTrimmed |
							lastTrimmed := blk lines last trimLeft.
							self assert: ((lastTrimmed beginsWith: 'ret ') or: [
									 lastTrimmed beginsWith: 'unreachable' ]) ]
						ifFalse: [
							(succPair at: 2) do: [ :lbl | self assert: (bmap includesKey: lbl) ] ] ].
			LLVMCanonicalModule
				simulateBlockTosForLines: blk lines
				inHasTos: false
				terminatingSet: termSet.
			LLVMCanonicalModule
				simulateBlockTosForLines: blk lines
				inHasTos: true
				terminatingSet: termSet.
			blk lines do: [ :ln |
				| cleaned |
				cleaned := LLVMCanonicalModule
					           cleanIrLine: ln
					           prefix: 'h_0_s0_'
					           profMap: mod profMap.
				self deny: (cleaned includes: $;) ] ] ]
]

{ #category : 'tests - real repo parity' }
LLVMCanonicalAndInterpPreparerTest >> testRealInterpCAllFourModesIfAvailable [

	| repo interpFile bridgeDir src p1 jit aot jitAot cmakeOut |
	repo := self pharoVmRepoRootOrNil.
	repo ifNil: [ ^ self ].
	interpFile := self
		              findExistingRelativePath: #(
				              'build-wasm/host/generated/64/vm/src/interp.c'
				              'build/build/generated/64/vm/src/interp.c'
				              'build/generated/64/vm/src/interp.c'
				              'build-wasm/vmmaker/stackvm/generated/64/vm/src/interp.c' )
		              in: repo.
	interpFile ifNil: [ ^ self ].

	bridgeDir := (repo resolveString: 'src/llvmir/src') fullName.
	src := interpFile readStreamEncoded: 'utf8' do: [ :s | s contents ].

	p1 := LLVMInterpPreparer
		      prepareInterpSource: src
		      bridgeDir: bridgeDir
		      withJIT: false
		      withAOT: false.
	jit := LLVMInterpPreparer
		       prepareInterpSource: src
		       bridgeDir: bridgeDir
		       withJIT: true
		       withAOT: false.
	aot := LLVMInterpPreparer
		       prepareInterpSource: src
		       bridgeDir: bridgeDir
		       withJIT: false
		       withAOT: true.
	jitAot := LLVMInterpPreparer
		          prepareInterpSource: src
		          bridgeDir: bridgeDir
		          withJIT: true
		          withAOT: true.

	{ p1. jit. aot. jitAot } do: [ :txt |
		self deny: (txt includes: Character cr).
		self assert: (txt includesSubstring: 'interpretGeneric(sqInt hotEntry, sqInt hotArg)').
		self assert: (txt includesSubstring: '#include "' , bridgeDir , '/runtime_bridge.inc"') ].
	self assert: jitAot size > jit size.
	self assert: jit size > aot size.
	self assert: aot size > p1 size.

	cmakeOut := repo resolveString: 'build/stack-llvm-jit-aot/llvmir/interp_llvmir.c'.
	cmakeOut exists ifTrue: [
		| expected |
		expected := cmakeOut readStreamEncoded: 'utf8' do: [ :s | s contents ].
		(expected includesSubstring: '#include "' , bridgeDir , '/runtime_bridge.inc"')
			ifTrue: [ self assert: jitAot equals: expected ] ]
]

{ #category : 'tests - preparer errors' }
LLVMCanonicalAndInterpPreparerTest >> testRedefineSignalsErrorOnWrongOldValueMissingOrDuplicate [

	| wrongVal missingMacro dupMacro |
	wrongVal := self syntheticInterpSource
		            copyReplaceAll: '#define MethodCacheEntries 0x400'
		            with: '#define MethodCacheEntries 0x800'.
	self
		should: [
			LLVMInterpPreparer
				prepareInterpSource: wrongVal
				bridgeDir: '/bridge'
				withJIT: false
				withAOT: false ]
		raise: Error.

	missingMacro := self syntheticInterpSource
		                copyReplaceAll: '#define AtCacheMask 0x1C' , String lf
		                with: ''.
	self
		should: [
			LLVMInterpPreparer
				prepareInterpSource: missingMacro
				bridgeDir: '/bridge'
				withJIT: false
				withAOT: false ]
		raise: Error.

	dupMacro := '#define MethodCacheEntries 0x400' , String lf , self syntheticInterpSource.
	self
		should: [
			LLVMInterpPreparer
				prepareInterpSource: dupMacro
				bridgeDir: '/bridge'
				withJIT: false
				withAOT: false ]
		raise: Error
]

{ #category : 'tests - preparer errors' }
LLVMCanonicalAndInterpPreparerTest >> testRewriteInSignalsErrorOnZeroOrDuplicateOccurrences [

	self
		should: [
			LLVMInterpPreparer
				rewriteIn: 'alpha beta'
				old: 'gamma'
				new: 'delta'
				count: 1
				label: 'missing anchor' ]
		raise: Error.
	self
		should: [
			LLVMInterpPreparer
				rewriteIn: 'alpha alpha'
				old: 'alpha'
				new: 'beta'
				count: 1
				label: 'duplicate anchor' ]
		raise: Error.

	"Removing interpret() or duplicating an expected single anchor in interp.c must signal Error"
	self
		should: [
			LLVMInterpPreparer
				prepareInterpSource: '/* empty */'
				bridgeDir: '/bridge'
				withJIT: false
				withAOT: false ]
		raise: Error
]

{ #category : 'tests - canonical' }
LLVMCanonicalAndInterpPreparerTest >> testSimulateBlockTosAcrossStackIntrinsics [

	| mod termSet addFn map |
	mod := LLVMCanonicalModule fromString: self syntheticCanonicalIr.
	termSet := LLVMHotStateOffsets pass1TerminatingIntrinsics.
	addFn := mod functionNamed: 'bc_send_add'.
	map := addFn blockMap.

	"Block 0 pops TOS -> outgoing hasTos is false"
	self deny: (LLVMCanonicalModule
			 simulateBlockTosForLines: (map at: '0') lines
			 inHasTos: true
			 terminatingSet: termSet).

	"fast.smi calls vm_stack_replace_top -> outgoing hasTos is true"
	self assert: (LLVMCanonicalModule
			 simulateBlockTosForLines: (map at: 'fast.smi') lines
			 inHasTos: false
			 terminatingSet: termSet).

	"sw.zero calls vm_stack_drop -> outgoing hasTos is false"
	self deny: (LLVMCanonicalModule
			 simulateBlockTosForLines: (map at: 'sw.zero') lines
			 inHasTos: true
			 terminatingSet: termSet).

	"sw.two calls vm_stack_flush -> outgoing hasTos is false"
	self deny: (LLVMCanonicalModule
			 simulateBlockTosForLines: (map at: 'sw.two') lines
			 inHasTos: true
			 terminatingSet: termSet)
]

{ #category : 'tests - preparer errors' }
LLVMCanonicalAndInterpPreparerTest >> testTransformSignalsErrorOnBrokenExtOrCommonSendOrAddNewMethodToCache [

	| brokenExt brokenSend brokenCache |
	brokenExt := self syntheticInterpSource
		             copyReplaceAll: (self joinLines: #(
					              '			break;'
					              '			case 225:' ))
		             with: (self joinLines: #(
					              '			return 0;'
					              '			case 225:' )).
	self
		should: [
			LLVMInterpPreparer
				prepareInterpSource: brokenExt
				bridgeDir: '/bridge'
				withJIT: false
				withAOT: false ]
		raise: Error.

	brokenSend := self syntheticInterpSource
		              copyReplaceAll: '/* begin activateNewMethod */'
		              with: '/* missing activate */'.
	self
		should: [
			LLVMInterpPreparer
				prepareInterpSource: brokenSend
				bridgeDir: '/bridge'
				withJIT: false
				withAOT: false ]
		raise: Error.

	brokenCache := self syntheticInterpSource
		               copyReplaceAll:
		               '			GIV(methodCache)[_probe + MethodCachePrimFunction] = ((sqIntptr_t) primitiveFunctionPointer );'
		               with: '			/* missing second store */'.
	self
		should: [
			LLVMInterpPreparer
				prepareInterpSource: brokenCache
				bridgeDir: '/bridge'
				withJIT: false
				withAOT: false ]
		raise: Error
]
