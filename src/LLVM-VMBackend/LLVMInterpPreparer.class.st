"
Pure-Smalltalk port of the former Python tool `prepare_interp.py`.

Transforms Slang-generated StackInterpreter `interp.c` into `interp_llvmir.c`:
1. Renames `interpret()` -> `static __attribute__((noinline)) sqInt interpretGeneric(sqInt hotEntry, sqInt hotArg)` executing one bytecode (including any `extA`/`extB` prefix) or finishing one slow send/return before returning to the LLVM-IR Pass 1 threaded interpreter.
2. Enlarges `methodCache` to 4096 x 8-word (64-byte aligned) entries holding precomputed activation metadata and enlarges `atCache` to 64 entries.
3. Installs GC, `become:`, CompiledMethod bytecode write, and snapshot invalidation hooks for Pass 1, Pass 2 (`withJIT: true`), and Pass 3 (`withAOT: true`).
4. Installs Stage 3 auto-vectorized SIMD primitive hooks (`primitiveStringCompareWith`, `primitiveCompareBytes`, `primitiveStringReplace`, and named primitive resolution).
5. Emits `#include ""<bridgeDir>/runtime_bridge.inc""` immediately before `interpretGeneric()`.
"
Class {
	#name : 'LLVMInterpPreparer',
	#superclass : 'Object',
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'private - rewriting' }
LLVMInterpPreparer class >> appendBeforeCloseOfFunction: fnHeader statement: stmtString in: textString missingMessage: errMsg [

	| count start closeIdx |
	count := self countOccurrencesOf: fnHeader in: textString.
	count = 1 ifFalse: [ self fail: errMsg ].
	start := textString findString: fnHeader startingAt: 1.
	closeIdx := textString findString: self closeBraceMarker startingAt: start.
	closeIdx = 0 ifTrue: [ self fail: errMsg , ' (missing closing brace)' ].
	^ String new: textString size + stmtString size streamContents: [ :s |
		  s
			  nextPutAll: (textString copyFrom: 1 to: closeIdx - 1);
			  nextPutAll: stmtString;
			  nextPutAll: (textString copyFrom: closeIdx to: textString size) ]
]

{ #category : 'private - constants' }
LLVMInterpPreparer class >> closeBraceMarker [

	^ String lf , '}' , String lf
]

{ #category : 'private - scanning' }
LLVMInterpPreparer class >> countOccurrencesOf: needle in: haystack [

	| count pos hit step |
	needle isEmpty ifTrue: [ ^ 0 ].
	count := 0.
	pos := 1.
	step := needle size.
	[
		hit := haystack findString: needle startingAt: pos.
		hit > 0 ] whileTrue: [
		count := count + 1.
		pos := hit + step ].
	^ count
]

{ #category : 'private - scanning' }
LLVMInterpPreparer class >> enclosingTopLevelFunctionBefore: markerIndex in: textString [
	"Find the last match of `^([A-Za-z_][A-Za-z0-9_]*)\(` strictly before markerIndex (1-based)."

	| lineEnd |
	lineEnd := markerIndex - 1.
	[ lineEnd >= 1 ] whileTrue: [
		| prevLf lineStart parenIdx |
		prevLf := lineEnd.
		[ prevLf >= 1 and: [ (textString at: prevLf) ~~ Character lf ] ]
			whileTrue: [ prevLf := prevLf - 1 ].
		lineStart := prevLf + 1.
		(lineStart <= lineEnd and: [ self isCIdentStartChar: (textString at: lineStart) ]) ifTrue: [
			parenIdx := lineStart + 1.
			[ parenIdx <= lineEnd and: [ self isCIdentContChar: (textString at: parenIdx) ] ]
				whileTrue: [ parenIdx := parenIdx + 1 ].
			(parenIdx <= lineEnd and: [ (textString at: parenIdx) == $( ]) ifTrue: [
				^ textString copyFrom: lineStart to: parenIdx - 1 ] ].
		lineEnd := prevLf - 1 ].
	^ nil
]

{ #category : 'private - errors' }
LLVMInterpPreparer class >> fail: aMessageString [

	Error signal: 'prepare_interp: ' , aMessageString
]

{ #category : 'private - transforms' }
LLVMInterpPreparer class >> hookAddNewMethodToCacheIn: tailString [

	| fnHdr start closeIdx fnTxt oldStore storeCount newFnTxt pos step |
	fnHdr := self joinLines: #( '' 'addNewMethodToCache(sqInt _classObj)' '{' ).
	start := tailString findString: fnHdr startingAt: 1.
	start = 0 ifTrue: [ self fail: 'addNewMethodToCache not found after interpret()' ].
	closeIdx := tailString findString: self closeBraceMarker startingAt: start.
	closeIdx = 0 ifTrue: [ self fail: 'addNewMethodToCache closing brace not found' ].
	fnTxt := tailString copyFrom: start to: closeIdx - 1.
	oldStore := 'GIV(methodCache)[_probe + MethodCachePrimFunction] = ((sqIntptr_t) primitiveFunctionPointer );'.
	storeCount := self countOccurrencesOf: oldStore in: fnTxt.
	storeCount = 2 ifFalse: [
		self fail: 'addNewMethodToCache stores MethodCachePrimFunction '
			, storeCount printString , ' times, expected 2' ].
	pos := 1.
	step := oldStore size.
	newFnTxt := String new: fnTxt size + 200 streamContents: [ :s |
		            | replaced hit |
		            replaced := 0.
		            [
			            hit := fnTxt findString: oldStore startingAt: pos.
			            hit > 0 ] whileTrue: [
			            | tabStart tabs |
			            tabStart := hit - 1.
			            [ tabStart >= 1 and: [ (fnTxt at: tabStart) == Character tab ] ]
				            whileTrue: [ tabStart := tabStart - 1 ].
			            (tabStart < (hit - 1) and: [
				             tabStart >= 1 and: [ (fnTxt at: tabStart) == Character lf ] ])
				            ifTrue: [
					            tabs := fnTxt copyFrom: tabStart + 1 to: hit - 1.
					            s
						            nextPutAll: (fnTxt copyFrom: pos to: hit + step - 1);
						            lf;
						            nextPutAll: tabs;
						            nextPutAll: 'llvmirFillMethodCacheEntry(&GIV(methodCache)[_probe], GIV(newMethod));'.
					            replaced := replaced + 1 ]
				            ifFalse: [ s nextPutAll: (fnTxt copyFrom: pos to: hit + step - 1) ].
			            pos := hit + step ].
		            s nextPutAll: (fnTxt copyFrom: pos to: fnTxt size).
		            replaced = 2 ifFalse: [
			            self fail: 'addNewMethodToCache indented MethodCachePrimFunction stores mismatch' ] ].
	^ String new: tailString size + (newFnTxt size - fnTxt size) streamContents: [ :s |
		  s
			  nextPutAll: (tailString copyFrom: 1 to: start - 1);
			  nextPutAll: newFnTxt;
			  nextPutAll: (tailString copyFrom: closeIdx to: tailString size) ]
]

{ #category : 'private - transforms' }
LLVMInterpPreparer class >> hookAotInvalidationInTail: tailString andBody: bodyString [
	"Answer { newTail . newBody } for Pass 3 AOT-only mode (`withJIT: false withAOT: true`)."

	| tail body |
	tail := self
		        hookFlushMethodCacheIn: tailString
		        nonGcHook: 'llvmir_aot_invalidate_all();'
		        gcHook: 'llvmir_aot_clear_ksel();'.
	tail := self
		        rewriteIn: tail
		        old: '/* end flushMethodCacheForMethod: */'
		        new: 'llvmir_aot_flush_method(_oldMethod);' , String lf , String tab
			        , '/* end flushMethodCacheForMethod: */'
		        count: 1
		        label: 'AOT flushMethodCacheForMethod hook'.
	tail := self
		        appendBeforeCloseOfFunction: (self joinLines: #( '' 'primitiveFlushCacheBySelector(void)' '{' ))
		        statement: String lf , String tab , 'llvmir_aot_flush_selector();'
		        in: tail
		        missingMessage: 'primitiveFlushCacheBySelector not found'.
	tail := self
		        rewriteInFunction: (self joinLines: #( '' 'postBecomeAction(sqInt _theBecomeEffectsFlags)' '{' ))
		        in: tail
		        old: 'if (_theBecomeEffectsFlags != 0) {'
		        new: (self joinLines: #(
				          'llvmir_aot_clear_ksel();'
				          '	if (_theBecomeEffectsFlags != 0) {'
				          '		llvmir_clean_closure_invalidate(1);'
				          '		llvmir_aot_invalidate_all();' ))
		        count: 1
		        label: 'AOT postBecomeAction hook'
		        missingMessage: 'postBecomeAction not found'.
	tail := self
		        rewriteInFunction: (self joinLines: #( '' 'primitiveAtPut(void)' '{' ))
		        in: tail
		        old: (self joinLines: #(
				          '/* end stObject:at:put: */'
				          '	}'
				          '	if (!GIV(primFailCode)) {' ))
		        new: (self joinLines: #(
				          '/* end stObject:at:put: */'
				          '	}'
				          '	if (!GIV(primFailCode)) {'
				          '		if ((((usqInt)longAt(_rcvr) >> 24) & 31) >= 24) llvmir_aot_flush_method(_rcvr);' ))
		        count: 1
		        label: 'AOT primitiveAtPut compiledMethod guard'
		        missingMessage: 'primitiveAtPut not found'.
	tail := self
		        rewriteInFunction: (self joinLines: #( '' 'primitiveStringAtPut(void)' '{' ))
		        in: tail
		        old: (self joinLines: #(
				          'if (!GIV(primFailCode)) {'
				          '		/* begin pop:thenPush: */' ))
		        new: (self joinLines: #(
				          'if (!GIV(primFailCode)) {'
				          '		if ((((usqInt)longAt(_rcvr) >> 24) & 31) >= 24) llvmir_aot_flush_method(_rcvr);'
				          '		/* begin pop:thenPush: */' ))
		        count: 1
		        label: 'AOT primitiveStringAtPut compiledMethod guard'
		        missingMessage: 'primitiveStringAtPut not found'.
	body := self
		        rewriteIn: bodyString
		        old: (self joinLines: #(
				          '/* end commonVariable:at:put:cacheIndex: */'
				          '							}'
				          '							if (!GIV(primFailCode)) {' ))
		        new: (self joinLines: #(
				          '/* end commonVariable:at:put:cacheIndex: */'
				          '							}'
				          '							if (!GIV(primFailCode)) {'
				          '								if ((((usqInt)longAt(_rcvr) >> 24) & 31) >= 24) llvmir_aot_flush_method(_rcvr);' ))
		        count: 1
		        label: 'AOT bytecodePrimAtPut compiledMethod guard'.
	tail := self
		        rewriteInFunction: String lf , 'voidVMStateForSnapshotFlushingExternalPrimitivesIf('
		        in: tail
		        old: '_activeContext = divorceAllFrames();'
		        new: (self joinLines: #(
				          '_activeContext = divorceAllFrames();'
				          '	llvmir_aot_invalidate_all();' ))
		        count: 1
		        label: 'AOT voidVMStateForSnapshot hook'
		        missingMessage: 'voidVMStateForSnapshotFlushingExternalPrimitivesIf not found'.
	^ { tail. body }
]

{ #category : 'private - transforms' }
LLVMInterpPreparer class >> hookFlushMethodCacheIn: textString nonGcHook: nonGcHookString gcHook: gcHookString [
	"Hook `/* end flushMethodCache */` distinguishing GC-only flushes (`fullGC`, `forgetFreedClassIndices`) from code/cache invalidation sites."

	| marker gcSeen nonGcCount pos step out |
	marker := '/* end flushMethodCache */'.
	gcSeen := Dictionary new
		          at: 'fullGC' put: 0;
		          at: 'forgetFreedClassIndices' put: 0;
		          yourself.
	nonGcCount := 0.
	pos := 1.
	step := marker size.
	out := String new: textString size + 512 streamContents: [ :s |
		       | hit |
		       [
			       hit := textString findString: marker startingAt: pos.
			       hit > 0 ] whileTrue: [
			       | fnName |
			       s nextPutAll: (textString copyFrom: pos to: hit - 1).
			       fnName := self enclosingTopLevelFunctionBefore: hit in: textString.
			       (fnName notNil and: [ gcSeen includesKey: fnName ])
				       ifTrue: [
					       gcSeen at: fnName put: (gcSeen at: fnName) + 1.
					       gcHookString isEmpty
						       ifTrue: [ s nextPutAll: marker ]
						       ifFalse: [
							       s
								       nextPutAll: gcHookString;
								       lf;
								       tab;
								       nextPutAll: marker ] ]
				       ifFalse: [
					       nonGcCount := nonGcCount + 1.
					       s
						       nextPutAll: nonGcHookString;
						       lf;
						       tab;
						       nextPutAll: marker ].
			       pos := hit + step ].
		       s nextPutAll: (textString copyFrom: pos to: textString size) ].
	#( 'fullGC' 'forgetFreedClassIndices' ) do: [ :fn |
		| cnt |
		cnt := gcSeen at: fn.
		cnt = 1 ifFalse: [
			self fail: 'hook_flush_method_cache: expected 1 flushMethodCache in '
				, fn , ', found ' , cnt printString ] ].
	nonGcCount < 1 ifTrue: [
		self fail: 'hook_flush_method_cache: expected at least 1 non-GC flushMethodCache site' ].
	^ out
]

{ #category : 'private - transforms' }
LLVMInterpPreparer class >> hookJitInvalidationInTail: tailString andBody: bodyString withAOT: aotBool [
	"Answer { newTail . newBody } for Pass 2 JIT mode (`withJIT: true`, with or without Pass 3 AOT)."

	| gcHook becomeNew tail body |
	gcHook := aotBool
		          ifTrue: [ 'llvmir_jit_flush_all_gc(); llvmir_aot_clear_ksel();' ]
		          ifFalse: [ 'llvmir_jit_flush_all_gc();' ].
	tail := self
		        hookFlushMethodCacheIn: tailString
		        nonGcHook: 'llvmir_jit_flush_all();'
		        gcHook: gcHook.
	tail := self
		        rewriteIn: tail
		        old: '/* end flushMethodCacheFrom:to: */'
		        new: 'llvmir_jit_on_scavenge();' , String lf , String tab , String tab
			        , '/* end flushMethodCacheFrom:to: */'
		        count: 1
		        label: 'JIT scavenge hook'.
	tail := self
		        rewriteIn: tail
		        old: '/* end flushMethodCacheForMethod: */'
		        new: 'llvmir_jit_flush_method(_oldMethod);' , String lf , String tab
			        , '/* end flushMethodCacheForMethod: */'
		        count: 1
		        label: 'JIT flushMethodCacheForMethod hook'.
	tail := self
		        appendBeforeCloseOfFunction: (self joinLines: #( '' 'primitiveFlushCacheBySelector(void)' '{' ))
		        statement: String lf , String tab , 'llvmir_jit_flush_selector(_selector);'
		        in: tail
		        missingMessage: 'primitiveFlushCacheBySelector not found'.
	"Without flags the object was plain data, not a symbol, class, method or pointer object: the JIT caches
	 do not refer to it. Every pinInMemory of a byte array comes here, so flush nothing for it.
	 Ordinary pointer objects have a flush of their own, which keeps the compiled code."
	becomeNew := (aotBool
			              ifTrue: [ 'llvmir_aot_clear_ksel();' , String lf , String tab ]
			              ifFalse: [ '' ])
	             , (self joinLines: #(
			                'if (_theBecomeEffectsFlags != 0) {'
			                '		llvmir_clean_closure_invalidate(1);'
			                '		if (_theBecomeEffectsFlags & ~(BecamePointerObjectFlag | OldBecameNewFlag))'
			                '			llvmir_jit_flush_all();'
			                '		else'
			                '			llvmir_jit_flush_plain_become();' )).
	tail := self
		        rewriteInFunction: (self joinLines: #( '' 'postBecomeAction(sqInt _theBecomeEffectsFlags)' '{' ))
		        in: tail
		        old: 'if (_theBecomeEffectsFlags != 0) {'
		        new: becomeNew
		        count: 1
		        label: 'JIT postBecomeAction hook'
		        missingMessage: 'postBecomeAction not found'.
	tail := self
		        rewriteInFunction: (self joinLines: #( '' 'primitiveAtPut(void)' '{' ))
		        in: tail
		        old: (self joinLines: #(
				          '/* end stObject:at:put: */'
				          '	}'
				          '	if (!GIV(primFailCode)) {' ))
		        new: (self joinLines: #(
				          '/* end stObject:at:put: */'
				          '	}'
				          '	if (!GIV(primFailCode)) {'
				          '		if ((((usqInt)longAt(_rcvr) >> 24) & 31) >= 24) llvmir_jit_flush_method_on_write(_rcvr);' ))
		        count: 1
		        label: 'JIT primitiveAtPut compiledMethod guard'
		        missingMessage: 'primitiveAtPut not found'.
	tail := self
		        rewriteInFunction: (self joinLines: #( '' 'primitiveStringAtPut(void)' '{' ))
		        in: tail
		        old: (self joinLines: #(
				          'if (!GIV(primFailCode)) {'
				          '		/* begin pop:thenPush: */' ))
		        new: (self joinLines: #(
				          'if (!GIV(primFailCode)) {'
				          '		if ((((usqInt)longAt(_rcvr) >> 24) & 31) >= 24) llvmir_jit_flush_method_on_write(_rcvr);'
				          '		/* begin pop:thenPush: */' ))
		        count: 1
		        label: 'JIT primitiveStringAtPut compiledMethod guard'
		        missingMessage: 'primitiveStringAtPut not found'.
	body := self
		        rewriteIn: bodyString
		        old: (self joinLines: #(
				          '/* end commonVariable:at:put:cacheIndex: */'
				          '							}'
				          '							if (!GIV(primFailCode)) {' ))
		        new: (self joinLines: #(
				          '/* end commonVariable:at:put:cacheIndex: */'
				          '							}'
				          '							if (!GIV(primFailCode)) {'
				          '								if ((((usqInt)longAt(_rcvr) >> 24) & 31) >= 24) llvmir_jit_flush_method_on_write(_rcvr);' ))
		        count: 1
		        label: 'JIT bytecodePrimAtPut compiledMethod guard'.
	tail := self
		        rewriteInFunction: String lf , 'voidVMStateForSnapshotFlushingExternalPrimitivesIf('
		        in: tail
		        old: '_activeContext = divorceAllFrames();'
		        new: (self joinLines: #(
				          '_activeContext = divorceAllFrames();'
				          '	llvmir_jit_flush_all();' ))
		        count: 1
		        label: 'JIT voidVMStateForSnapshot hook'
		        missingMessage: 'voidVMStateForSnapshotFlushingExternalPrimitivesIf not found'.
	tail := self
		        rewriteInFunction: String lf , 'setDesiredStackPageBytes('
		        in: tail
		        old: 'GIV(desiredStackPageBytes) = _desiredBytes;'
		        new: 'GIV(desiredStackPageBytes) = (_desiredBytes == 0) ? 7168 : _desiredBytes;'
		        count: 1
		        label: 'JIT default 8KB stackPageBytes hook'
		        missingMessage: 'setDesiredStackPageBytes not found'.
	^ { tail. body }
]

{ #category : 'private - transforms' }
LLVMInterpPreparer class >> hookPass1InvalidationInTail: tailString [
	"Pure Pass 1 (Native or WebAssembly): keep CleanBlockClosure classIndex cache Reflectivity-safe."

	| tail |
	tail := self
		        hookFlushMethodCacheIn: tailString
		        nonGcHook: 'llvmir_clean_closure_invalidate(0);'
		        gcHook: ''.
	tail := self
		        rewriteIn: tail
		        old: '/* end flushMethodCacheForMethod: */'
		        new: 'llvmir_clean_closure_invalidate(0);' , String lf , String tab
			        , '/* end flushMethodCacheForMethod: */'
		        count: 1
		        label: 'Pass1 flushMethodCacheForMethod hook'.
	tail := self
		        appendBeforeCloseOfFunction: (self joinLines: #( '' 'primitiveFlushCacheBySelector(void)' '{' ))
		        statement: String lf , String tab , 'llvmir_clean_closure_invalidate(0);'
		        in: tail
		        missingMessage: 'primitiveFlushCacheBySelector not found'.
	tail := self
		        rewriteInFunction: (self joinLines: #( '' 'postBecomeAction(sqInt _theBecomeEffectsFlags)' '{' ))
		        in: tail
		        old: 'if (_theBecomeEffectsFlags != 0) {'
		        new: (self joinLines: #(
				          'if (_theBecomeEffectsFlags != 0) {'
				          '		llvmir_clean_closure_invalidate(1);' ))
		        count: 1
		        label: 'Pass1 postBecomeAction hook'
		        missingMessage: 'postBecomeAction not found'.
	tail := self
		        rewriteInFunction: String lf , 'voidVMStateForSnapshotFlushingExternalPrimitivesIf('
		        in: tail
		        old: '_activeContext = divorceAllFrames();'
		        new: (self joinLines: #(
				          '_activeContext = divorceAllFrames();'
				          '	llvmir_clean_closure_invalidate(1);' ))
		        count: 1
		        label: 'Pass1 voidVMStateForSnapshot hook'
		        missingMessage: 'voidVMStateForSnapshotFlushingExternalPrimitivesIf not found'.
	^ tail
]

{ #category : 'private - transforms' }
LLVMInterpPreparer class >> hookPrimitiveObjectAtPutIn: tailString withJIT: jitBool withAOT: aotBool [

	| fnHdr count stmt |
	fnHdr := self joinLines: #( '' 'primitiveObjectAtPut(void)' '{' ).
	count := self countOccurrencesOf: fnHdr in: tailString.
	count = 1 ifFalse: [
		self fail: 'primitiveObjectAtPut found ' , count printString , ' times in tail' ].
	stmt := (jitBool and: [ aotBool ])
		        ifTrue: [
			        self joinLines: #(
					        ''
					        '	if (_index == 1 && (llvmir_jit_maybe_seen((Oop)_thisReceiver) || llvmir_aot_is_seen_or_old((Oop)_thisReceiver))) llvmirRefillMethodCache();'
					        '	llvmir_jit_flush_method_on_write(_thisReceiver);'
					        '	llvmir_aot_flush_method(_thisReceiver);' ) ]
		        ifFalse: [
			        jitBool
				        ifTrue: [
					        self joinLines: #(
							        ''
							        '	if (_index == 1 && llvmir_jit_maybe_seen((Oop)_thisReceiver)) llvmirRefillMethodCache();'
							        '	llvmir_jit_flush_method_on_write(_thisReceiver);' ) ]
				        ifFalse: [
					        aotBool
						        ifTrue: [
							        self joinLines: #(
									        ''
									        '	if (_index == 1 && llvmir_aot_is_seen_or_old((Oop)_thisReceiver)) llvmirRefillMethodCache();'
									        '	llvmir_aot_flush_method(_thisReceiver);' ) ]
						        ifFalse: [
							        String lf , String tab , 'if (_index == 1) llvmirRefillMethodCache();' ] ] ].
	^ self
		  appendBeforeCloseOfFunction: fnHdr
		  statement: stmt
		  in: tailString
		  missingMessage: 'primitiveObjectAtPut not found'
]

{ #category : 'private - transforms' }
LLVMInterpPreparer class >> hookSimdPrimitivesIn: tailString [
	"Stage 3: Hook single-source auto-vectorized SIMD kernels into numbered primitives (105, 156, 158) and named primitive resolution."

	| tail scwOld scwNew srOld srNew extCall1 extCall2 simdResolveStmt |
	scwOld := self joinLines: #(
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
		          '	}' ).
	scwNew := self joinLines: #(
		          '	(void)_c1; (void)_c12; (void)_c2; (void)_c22; (void)_i; (void)_i2; (void)_min; (void)_min2;'
		          '	_result = (sqInt)llvmir_simd_compare_bytes_collated('
		          '		(const uint8_t *)(uintptr_t)(_string1 + BaseHeaderSize), (int64_t)_strLength1,'
		          '		(const uint8_t *)(uintptr_t)(_string2 + BaseHeaderSize), (int64_t)_strLength2,'
		          '		(_order == null) ? (const uint8_t *)0 : (const uint8_t *)(uintptr_t)(_order + BaseHeaderSize));' ).
	tail := self
		        rewriteInFunction: (self joinLines: #( '' 'primitiveStringCompareWith(void)' '{' ))
		        in: tailString
		        old: scwOld
		        new: scwNew
		        count: 1
		        label: 'SIMD primitiveStringCompareWith'
		        missingMessage: 'primitiveStringCompareWith not found'.
	tail := self
		        rewriteInFunction: (self joinLines: #( '' 'primitiveCompareBytes(void)' '{' ))
		        in: tail
		        old: '_result = memcmp(firstIndexableField(_arg1), firstIndexableField(_arg2), _len1);'
		        new: (self joinLines: #(
				          '#ifdef __EMSCRIPTEN__'
				          '	_result = !llvmir_simd_bytes_equal((const uint8_t *)firstIndexableField(_arg1), (const uint8_t *)firstIndexableField(_arg2), (int64_t)_len1);'
				          '#else'
				          '	_result = memcmp(firstIndexableField(_arg1), firstIndexableField(_arg2), _len1);'
				          '#endif' ))
		        count: 1
		        label: 'SIMD primitiveCompareBytes'
		        missingMessage: 'primitiveCompareBytes not found'.
	srOld := self joinLines: #(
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
		         '		}' ).
	srNew := (self joinLines: #(
		          '		if (_array != _repl || _replStart >= _start) {'
		          '			sqInt _shift = (_arrayFmt >= (firstByteFormat())) ? 0'
		          '				: ((_arrayFmt >= (firstShortFormat())) ? 1'
		          '				: ((_arrayFmt >= (firstLongFormat())) ? 2 : 3));'
		          '			sqInt _nbytes = ((_stop - _start) + 1) << _shift;'
		          '			llvmir_simd_copy_bytes_fwd('
		          '				(uint8_t *)(uintptr_t)((_array + BaseHeaderSize) + ((sqInt)(((usqInt)(_start - 1)) << _shift))),'
		          '				(const uint8_t *)(uintptr_t)((_repl + BaseHeaderSize) + ((sqInt)(((usqInt)(_replStart - 1)) << _shift))),'
		          '				(int64_t)_nbytes);'
		          '		} else {' )) , String lf , srOld , String lf , String tab , String tab , '}'.
	tail := self
		        rewriteInFunction: (self joinLines: #( '' 'primitiveStringReplace(void)' '{' ))
		        in: tail
		        old: srOld
		        new: srNew
		        count: 1
		        label: 'SIMD primitiveStringReplace'
		        missingMessage: 'primitiveStringReplace not found'.
	extCall1 := '_addr = ioLoadExternalFunctionOfLengthFromModuleOfLengthAccessorDepthInto(_functionName + BaseHeaderSize, _functionLength, _moduleName + BaseHeaderSize, _moduleLength, &_accessorDepth);'.
	extCall2 := '_addr = ioLoadExternalFunctionOfLengthFromModuleOfLengthAccessorDepthInto(_functionName + BaseHeaderSize, _functionLength, _moduleName + BaseHeaderSize, _moduleLength, &GIV(metaAccessorDepth));'.
	simdResolveStmt := String lf , String tab
	                   , '_addr = llvmir_simd_resolve_named_prim((const char *)(uintptr_t)(_moduleName + BaseHeaderSize), (int64_t)_moduleLength, (const char *)(uintptr_t)(_functionName + BaseHeaderSize), (int64_t)_functionLength, (void (*)(void))_addr);'.
	tail := self
		        rewriteIn: tail
		        old: extCall1
		        new: extCall1 , simdResolveStmt
		        count: 1
		        label: 'SIMD primitiveExternalCall hook'.
	tail := self
		        rewriteIn: tail
		        old: extCall2
		        new: extCall2 , simdResolveStmt
		        count: 1
		        label: 'SIMD primitiveDoNamedPrimitiveWithArgs hook'.
	^ tail
]

{ #category : 'private - scanning' }
LLVMInterpPreparer class >> isCIdentContChar: aChar [

	| code |
	code := aChar asciiValue.
	^ (code >= 48 and: [ code <= 57 ])
		  or: [ (code >= 65 and: [ code <= 90 ])
		  or: [ (code >= 97 and: [ code <= 122 ])
		  or: [ aChar == $_ ] ] ]
]

{ #category : 'private - scanning' }
LLVMInterpPreparer class >> isCIdentStartChar: aChar [

	| code |
	code := aChar asciiValue.
	^ (code >= 65 and: [ code <= 90 ])
		  or: [ (code >= 97 and: [ code <= 122 ])
		  or: [ aChar == $_ ] ]
]

{ #category : 'private - constants' }
LLVMInterpPreparer class >> joinLines: anArrayOfLines [

	^ String lf join: anArrayOfLines
]

{ #category : 'preparing' }
LLVMInterpPreparer class >> prepareInterpFile: interpPath to: outPath bridgeDir: bridgeDirString withJIT: jitBool withAOT: aotBool [
	"Read generated Slang `interp.c` at interpPath, apply all LLVM-IR Pass 1/2/3 & SIMD transformations, and write outPath in UTF-8 LF only when its content changed (preserving mtimes for incremental builds)."

	| inRef outRef src outText outBytes existingBytes tmpRef |
	inRef := interpPath asFileReference.
	outRef := outPath asFileReference.
	src := inRef readStreamEncoded: 'utf8' do: [ :s | s contents ].
	outText := self
		           prepareInterpSource: src
		           bridgeDir: bridgeDirString
		           withJIT: jitBool
		           withAOT: aotBool.
	outBytes := outText utf8Encoded.
	existingBytes := outRef exists
		                 ifTrue: [
			                 [ outRef binaryReadStreamDo: [ :s | s contents ] ]
				                 on: Error
				                 do: [ :ex | nil ] ]
		                 ifFalse: [ nil ].
	existingBytes = outBytes ifTrue: [ ^ outRef ].
	outRef parent ensureCreateDirectory.
	tmpRef := outRef parent / (outRef basename , '.tmp.' , UUID new asString36).
	[
		tmpRef ensureDelete.
		tmpRef binaryWriteStreamDo: [ :s | s nextPutAll: outBytes ].
		outRef ensureDelete.
		tmpRef moveTo: outRef ]
		ifCurtailed: [ tmpRef ensureDelete ].
	^ outRef
]

{ #category : 'preparing' }
LLVMInterpPreparer class >> prepareInterpSource: srcString bridgeDir: bridgeDirString withJIT: jitBool withAOT: aotBool [
	"Transform Slang-generated `interp.c` source string into `interp_llvmir.c` source string."

	| src startMarker defCount startHit bodyStart closeHit bodyEnd head body tail nMc nAc modePair bridgeInc |
	src := (srcString includes: Character cr)
		       ifTrue: [ srcString withUnixLineEndings ]
		       ifFalse: [ srcString ].
	startMarker := self joinLines: #( '' 'sqInt' 'interpret(void)' '{' ).
	defCount := self countOccurrencesOf: startMarker in: src.
	defCount = 1 ifFalse: [
		self fail: 'source has ' , defCount printString , ' interpret() definitions' ].
	startHit := src findString: startMarker startingAt: 1.
	bodyStart := startHit + 1.
	closeHit := src findString: self closeBraceMarker startingAt: bodyStart.
	closeHit = 0 ifTrue: [ self fail: 'interpret() closing brace not found' ].
	bodyEnd := closeHit + 2.
	head := src copyFrom: 1 to: startHit.
	body := src copyFrom: bodyStart to: bodyEnd.
	tail := src copyFrom: bodyEnd + 1 to: src size.

	"1. Transform interpret() -> static interpretGeneric(hotEntry, hotArg)"
	body := self transformInterpretBody: body.

	"2. Enlarge methodCache (4096 x 8 words, 64-byte aligned) and atCache (64 entries)"
	nMc := 4096.
	head := self redefine: 'MethodCacheEntries' from: '0x400' to: (self pyHex: nMc) in: head.
	head := self redefine: 'MethodCacheEntrySize' from: '4' to: '8' in: head.
	head := self redefine: 'MethodCacheMask' from: '0xFFC' to: (self pyHex: nMc - 1 * 8) in: head.
	head := self redefine: 'MethodCacheSize' from: '4096' to: (nMc * 8) printString in: head.
	head := self
		        rewriteIn: head
		        old: '_iss sqIntptr_t methodCache['
		        new: '__attribute__((aligned(64))) _iss sqIntptr_t methodCache['
		        count: 1
		        label: 'methodCache alignment'.

	nAc := 64.
	head := self redefine: 'AtCacheMask' from: '0x1C' to: (self pyHex: nAc - 1 * 4) in: head.
	head := self redefine: 'AtPutBase' from: '32' to: (nAc * 4) printString in: head.
	head := self redefine: 'AtCacheTotalSize' from: '64' to: (nAc * 8) printString in: head.
	head := self
		        rewriteIn: head
		        old: '#define AtCacheFmt 3' , String lf
		        new: '#define LLVMIR_ATIX(r) ((((usqInt)(r)) >> 1) & AtCacheMask)' , String lf
			        , '#define AtCacheFmt 3' , String lf
		        count: 1
		        label: 'AtCache index macro'.
	body := self
		        rewriteIn: body
		        old: '(((usqInt) _rcvr ) >> 1) & AtCacheMask'
		        new: 'LLVMIR_ATIX(_rcvr)'
		        count: 2
		        label: 'atCache index in interpretGeneric'.
	head := self
		        rewriteIn: head
		        old: '#define MethodCacheSelector 1' , String lf
		        new: '#define MethodCacheSelector 1' , String lf
			        , '#define LLVMIR_MCHASH(s, t) ((uint32_t)(s) ^ ((uint32_t)(t) << 3))' , String lf
		        count: 1
		        label: 'MCHASH macro'.

	"Rewrite methodCache hash sites in tail (addNewMethodToCache & lookup functions)"
	tail := self
		        rewriteIn: tail
		        old: 'GIV(messageSelector) ^ ((sqInt) (((usqInt) _classTag ) << 2) )'
		        new: 'LLVMIR_MCHASH(GIV(messageSelector), _classTag)'
		        count: 1
		        label: 'addNewMethodToCache hash'.
	tail := self
		        rewriteIn: tail
		        old: '_selector ^ ((sqInt) (((usqInt) _classTag ) << 2) )'
		        new: 'LLVMIR_MCHASH(_selector, _classTag)'
		        count: 2
		        label: 'lookupInMethodCache hash'.

	"Populate precomputed activation words in addNewMethodToCache"
	tail := self hookAddNewMethodToCacheIn: tail.

	"Refill precomputed activation metadata after two-way become: or method header mutation"
	tail := self
		        rewriteIn: tail
		        old: (self joinLines: #(
				          '/* end flushBecommedClassesInMethodCache */'
				          '		}' ))
		        new: (self joinLines: #(
				          '/* end flushBecommedClassesInMethodCache */'
				          '		}'
				          '		if (_theBecomeEffectsFlags & BecameCompiledMethodFlag) {'
				          '			llvmirRefillMethodCache();'
				          '		}' ))
		        count: 1
		        label: 'flushBecommedClassesInMethodCache post-refill'.
	tail := self
		        hookPrimitiveObjectAtPutIn: tail
		        withJIT: jitBool
		        withAOT: aotBool.

	jitBool
		ifTrue: [
			modePair := self hookJitInvalidationInTail: tail andBody: body withAOT: aotBool.
			tail := modePair at: 1.
			body := modePair at: 2 ]
		ifFalse: [
			aotBool
				ifTrue: [
					modePair := self hookAotInvalidationInTail: tail andBody: body.
					tail := modePair at: 1.
					body := modePair at: 2 ]
				ifFalse: [ tail := self hookPass1InvalidationInTail: tail ] ].

	"3. Stage 3 auto-vectorized SIMD primitive hooks"
	tail := self hookSimdPrimitivesIn: tail.

	"4. Include runtime_bridge.inc immediately before interpretGeneric()"
	bridgeInc := '#include "' , bridgeDirString , '/runtime_bridge.inc"' , String lf.
	^ String new: head size + bridgeInc size + body size + tail size streamContents: [ :s |
		  s
			  nextPutAll: head;
			  nextPutAll: bridgeInc;
			  nextPutAll: body;
			  nextPutAll: tail ]
]

{ #category : 'private - constants' }
LLVMInterpPreparer class >> pyHex: anInteger [

	^ '0x' , anInteger printStringHex asLowercase
]

{ #category : 'private - rewriting' }
LLVMInterpPreparer class >> redefine: macroName from: expectedOldValue to: newValue in: textString [
	"Match `^#define <macroName> (.*)$` multiline, assert single exact match with expectedOldValue, and replace with newValue."

	| prefix matches values pos n hit |
	prefix := '#define ' , macroName , ' '.
	matches := OrderedCollection new.
	values := OrderedCollection new.
	pos := 1.
	n := textString size.
	[
		hit := textString findString: prefix startingAt: pos.
		hit > 0 ] whileTrue: [
		(hit = 1 or: [ (textString at: hit - 1) == Character lf ])
			ifTrue: [
				| valStart lfIdx valEnd |
				valStart := hit + prefix size.
				lfIdx := textString indexOf: Character lf startingAt: valStart.
				valEnd := lfIdx = 0
					          ifTrue: [ n ]
					          ifFalse: [ lfIdx - 1 ].
				matches add: { valStart. valEnd }.
				values add: (textString copyFrom: valStart to: valEnd).
				pos := valEnd + 1 ]
			ifFalse: [ pos := hit + prefix size ] ].
	(values size = 1 and: [ values first = expectedOldValue ]) ifFalse: [
		self fail: 'expected #define ' , macroName , ' ' , expectedOldValue
			, ', found ' , values asArray printString ].
	^ String
		  new: textString size + newValue size - expectedOldValue size
		  streamContents: [ :s |
			  | span |
			  span := matches first.
			  s
				  nextPutAll: (textString copyFrom: 1 to: (span at: 1) - 1);
				  nextPutAll: newValue;
				  nextPutAll: (textString copyFrom: (span at: 2) + 1 to: n) ]
]

{ #category : 'private - rewriting' }
LLVMInterpPreparer class >> rewriteIn: textString old: oldString new: newString count: expectedCount label: labelString [

	| actual pos step |
	actual := self countOccurrencesOf: oldString in: textString.
	actual = expectedCount ifFalse: [
		self fail: labelString , ': expected ' , expectedCount printString
			, ' occurrence(s), found ' , actual printString , ':' , String lf
			, (oldString copyFrom: 1 to: (240 min: oldString size)) ].
	pos := 1.
	step := oldString size.
	^ String
		  new: textString size + (expectedCount * (newString size - oldString size))
		  streamContents: [ :s |
			  | hit |
			  [
				  hit := textString findString: oldString startingAt: pos.
				  hit > 0 ] whileTrue: [
				  s
					  nextPutAll: (textString copyFrom: pos to: hit - 1);
					  nextPutAll: newString.
				  pos := hit + step ].
			  s nextPutAll: (textString copyFrom: pos to: textString size) ]
]

{ #category : 'private - rewriting' }
LLVMInterpPreparer class >> rewriteInFunction: fnHeader in: textString old: oldString new: newString count: expectedCount label: labelString missingMessage: errMsg [

	| fnCount start closeIdx fnTxt newFnTxt |
	fnCount := self countOccurrencesOf: fnHeader in: textString.
	fnCount = 1 ifFalse: [ self fail: errMsg ].
	start := textString findString: fnHeader startingAt: 1.
	closeIdx := textString findString: self closeBraceMarker startingAt: start.
	closeIdx = 0 ifTrue: [ self fail: errMsg , ' (missing closing brace)' ].
	fnTxt := textString copyFrom: start to: closeIdx - 1.
	newFnTxt := self
		            rewriteIn: fnTxt
		            old: oldString
		            new: newString
		            count: expectedCount
		            label: labelString.
	^ String new: textString size + (newFnTxt size - fnTxt size) streamContents: [ :s |
		  s
			  nextPutAll: (textString copyFrom: 1 to: start - 1);
			  nextPutAll: newFnTxt;
			  nextPutAll: (textString copyFrom: closeIdx to: textString size) ]
]

{ #category : 'private - transforms' }
LLVMInterpPreparer class >> transformInterpretBody: bodyString [

	| body sendLabelCount sendIdx endFind findHit insertExec actHit nextLabel |
	body := self
		        rewriteIn: bodyString
		        old: (self joinLines: #( 'sqInt' 'interpret(void)' '{' ))
		        new: (self joinLines: #(
				          'static __attribute__((noinline)) sqInt'
				          'interpretGeneric(sqInt hotEntry, sqInt hotArg)'
				          '{' ))
		        count: 1
		        label: 'interpret signature'.
	body := self
		        rewriteIn: body
		        old: (self joinLines: #(
				          '	currentBytecode = byteAtPointer(++local_instructionPointer);'
				          '	/* end fetchByte */'
				          '	/* end fetchNextBytecode */'
				          '	while (1) {' ))
		        new: (self joinLines: #(
				          '	currentBytecode = byteAtPointer(local_instructionPointer);'
				          '	if (hotEntry == LLVMIR_HE_SEND) { lkupClassTag = hotArg; goto commonSendOrdinary; }'
				          '	if (hotEntry == LLVMIR_HE_EXECUTE) goto llvmirExecuteNewMethod;'
				          '	if (hotEntry == LLVMIR_HE_ACTIVATE) goto llvmirActivateNewMethod;'
				          '	if (hotEntry == LLVMIR_HE_RETURN) { localReturnValue = hotArg; goto commonReturn; }'
				          '	if (hotEntry == LLVMIR_HE_CALLERRETURN) { localReturnValue = hotArg; goto commonCallerReturn; }'
				          '	while (1) {'
				          '		llvmirGenericExt:' ))
		        count: 1
		        label: 'interpret entry loop'.

	"extA (224) and extB (225) loop back inside interpretGeneric to run the extended bytecode"
	#( #( 'extABytecode' 'case 225:' ) #( 'extBBytecode' 'case 226:' ) ) do: [ :pair |
		| lab nxt vmLabel cnt labIdx brkTarget brkHit repl |
		lab := pair at: 1.
		nxt := pair at: 2.
		vmLabel := 'VM_LABEL(' , lab , ')'.
		cnt := self countOccurrencesOf: vmLabel in: body.
		cnt = 1 ifFalse: [
			self fail: 'expected 1 ' , vmLabel , ', found ' , cnt printString ].
		labIdx := body findString: vmLabel startingAt: 1.
		brkTarget := (self joinLines: #( '			break;' )) , String lf , '			' , nxt.
		brkHit := body findString: brkTarget startingAt: labIdx.
		brkHit = 0 ifTrue: [ self fail: lab , ' does not end immediately before ' , nxt ].
		repl := '			goto llvmirGenericExt;' , String lf , '			' , nxt.
		body := (body copyFrom: 1 to: brkHit - 1) , repl
		        , (body copyFrom: brkHit + brkTarget size to: body size) ].

	"Labels inside commonSendOrdinary for HE_EXECUTE and HE_ACTIVATE"
	sendLabelCount := self countOccurrencesOf: 'VM_LABEL(commonSendOrdinary)' in: body.
	sendLabelCount = 1 ifFalse: [ self fail: 'expected 1 VM_LABEL(commonSendOrdinary)' ].
	sendIdx := body findString: 'VM_LABEL(commonSendOrdinary)' startingAt: 1.
	endFind := String tab , '/* end findNewMethodInClassTag:ifFound: */' , String lf.
	findHit := body findString: endFind startingAt: sendIdx.
	findHit = 0 ifTrue: [
		self fail: 'commonSendOrdinary missing end findNewMethodInClassTag:ifFound:' ].
	insertExec := findHit + endFind size.
	body := (body copyFrom: 1 to: insertExec - 1)
	        , '								llvmirExecuteNewMethod:' , String lf
	        , '								;' , String lf
	        , (body copyFrom: insertExec to: body size).
	actHit := body findString: '/* begin activateNewMethod */' startingAt: insertExec.
	nextLabel := body findString: 'VM_LABEL(' startingAt: insertExec.
	(actHit = 0 or: [ nextLabel > 0 and: [ nextLabel < actHit ] ]) ifTrue: [
		self fail: 'commonSendOrdinary missing begin activateNewMethod' ].
	body := (body copyFrom: 1 to: actHit - 1)
	        , 'llvmirActivateNewMethod:' , String lf
	        , (body copyFrom: actHit to: body size).

	"Return after executing one bytecode (or one extension sequence / slow send / return)"
	body := self
		        rewriteIn: body
		        old: (self joinLines: #(
				          '			break;'
				          '		}'
				          '	}'
				          '	local_instructionPointer -= 1;' ))
		        new: (self joinLines: #(
				          '			break;'
				          '		}'
				          '		GIV(framePointer) = (char *)local_framePointer;'
				          '		GIV(instructionPointer) = (char *)local_instructionPointer;'
				          '		GIV(stackPointer) = (char *)local_stackPointer;'
				          '		return 0;'
				          '	}'
				          '	local_instructionPointer -= 1;' ))
		        count: 1
		        label: 'interpret loop end'.
	^ body
]
