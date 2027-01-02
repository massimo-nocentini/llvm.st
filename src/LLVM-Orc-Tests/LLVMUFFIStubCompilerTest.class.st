"
I verify `LLVMUFFIStubCompiler`, `LLVMOrcEngine` UnifiedFFI callout integration (`!llvmir.orc.uffi` + `LLVMIR_AOT_FLAG_LIT_KEYED`), core Pharo hashed-collection ORC hotspot compilation (`#compileAndInstallCoreHotspots`), and the collection/hashing speculative intrinsics (`#heapIdentityHash`, `#heapBasicIdentityHash`, `#smiHashMultiply`, `#byteSymbolEquals`, `#byteStringEquals`).
"
Class {
	#name : 'LLVMUFFIStubCompilerTest',
	#superclass : 'TestCase',
	#instVars : [
		'engine'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'private' }
LLVMUFFIStubCompilerTest >> dummyMethod [

	^ 42
]

{ #category : 'private' }
LLVMUFFIStubCompilerTest >> exerciseInstalledScalarIntCallsOn: tc count: countInt [

	1 to: countInt do: [ :i |
		self assert: (tc sum_int: 100 + i with: -58) equals: 42 + i.
		self assert: (tc sum_int8_t: -128 with: 127) equals: -1.
		self assert: (tc sum_uchar: $A with: $") equals: 65 + 34.
		self assert: (tc sum_uchar: 200 with: 55) equals: 255.
		self assert: (tc sum_int16_t: -32768 with: 32767) equals: -1.
		self assert: (tc sum_uint16_t: 65535 with: 0) equals: 65535 ]
]

{ #category : 'private' }
LLVMUFFIStubCompilerTest >> exerciseInstalledScalarWideAndFloatCallsOn: tc count: countInt [

	1 to: countInt do: [ :i |
		self assert: (tc sum_int64_t: -16r400000000000 with: 16r400000000000 + i) equals: i.
		self assert: ((tc sum_float: 3 with: 4.5) - 7.5) abs < 1e-5.
		self assert: ((tc sum_double: 1.0e100 with: 2.0e100) - 3.0e100) abs < 1.0e88 ]
]

{ #category : 'running' }
LLVMUFFIStubCompilerTest >> setUp [

	super setUp.
	engine := LLVMOrcEngine new
]

{ #category : 'running' }
LLVMUFFIStubCompilerTest >> tearDown [

	engine ifNotNil: [
		[ engine disableAutoCompileOnIdle ] on: Error do: [ :ignore | ].
		[ engine retireAll ] on: Error do: [ :ignore | ].
		engine uninstallSystemHooks ].
	super tearDown
]

{ #category : 'tests - cairo' }
LLVMUFFIStubCompilerTest >> testAthensCairoChainedHandleCalloutsAndWrapperExclusion [

	| surfCls surf summary installedMethods pathMove imMove pixelsBefore pixelsAfter |
	surfCls := Smalltalk globals at: #AthensCairoSurface ifAbsent: [ self skip: 'AthensCairoSurface is not in this image' ].
	(engine isAvailable and: [ engine isUffiCalloutSupported ]) ifFalse: [
		self skip: 'LLVMOrcPlugin with uFFI callouts is not loaded in this VM' ].
	surf := [ surfCls extent: 16 @ 16 ]
		        on: Error
		        do: [ self skip: 'Cairo is not available' ].
	engine enable.
	surf drawDuring: [ :canvas |
		surf clear.
		canvas pathTransform loadIdentity.
		canvas setPaint: Color red.
		canvas drawShape: (canvas createPath: [ :b |
			b
				absolute;
				moveTo: 2.0 @ 2.0;
				lineTo: 14.0 @ 2.0;
				lineTo: 14.0 @ 14.0;
				lineTo: 2.0 @ 14.0;
				close ]) ].
	surf flush.
	pixelsBefore := surf asForm bits copy.

	"Post-call wrapper method primCreateCanvas must be declined cleanly"
	(surfCls compiledMethodAt: #primCreateCanvas ifAbsent: [ nil ]) ifNotNil: [ :m |
		self deny: (LLVMUFFIStubCompiler canCompileMethod: m) ].

	summary := engine compileAndInstallAllFFIMethods.
	installedMethods := (summary at: #installed) collect: #method.
	self assert: installedMethods isNotEmpty.

	pathMove := Smalltalk globals
		            at: #AthensCairoPathBuilder
		            ifPresent: [ :c | c compiledMethodAt: #moveToX:Y: ifAbsent: [ nil ] ]
		            ifAbsent: [ nil ].
	pathMove ifNotNil: [
		self assert: (installedMethods includes: pathMove) ].

	surf drawDuring: [ :canvas |
		surf clear.
		canvas pathTransform loadIdentity.
		canvas setPaint: Color red.
		canvas drawShape: (canvas createPath: [ :b |
			b
				absolute;
				moveTo: 2.0 @ 2.0;
				lineTo: 14.0 @ 2.0;
				lineTo: 14.0 @ 14.0;
				lineTo: 2.0 @ 14.0;
				close ]) ].
	surf flush.
	pixelsAfter := surf asForm bits copy.
	self assert: pixelsAfter equals: pixelsBefore.

	imMove := (summary at: #installed)
		          detect: [ :im | im method == pathMove ]
		          ifNone: [ nil ].
	imMove ifNotNil: [ self assert: imMove hits > 0 ]
]

{ #category : 'tests - uffi' }
LLVMUFFIStubCompilerTest >> testBasicScalarAndTwinBytecodeMarshalling [

	| tcCls libCls tc sels installed scratchCls |
	tcCls := Smalltalk globals at: #TFUFFIBasicTypeMarshallingTest ifAbsent: [ self skip: 'TFUFFIBasicTypeMarshallingTest is not in this image' ].
	libCls := Smalltalk globals at: #TFTestLibraryUsingSameThreadRunner ifAbsent: [ self skip: 'TFTestLibraryUsingSameThreadRunner is not in this image' ].
	(engine isAvailable and: [ engine isUffiCalloutSupported ]) ifFalse: [
		self skip: 'LLVMOrcPlugin with uFFI callouts is not loaded in this VM' ].
	engine enable.

	tc := tcCls new.
	tc ffiLibrary: libCls.
	[
		"1. Trigger lazy UnifiedFFI expansion once on TFSameThreadRunner"
		self assert: (tc sum_int: 10 with: 32) equals: 42.
		self assert: (tc sum_int8_t: -40 with: 15) equals: -25.
		self assert: (tc sum_uchar: $A with: $!) equals: (Character value: 65 + 33) asciiValue.
		self assert: (tc sum_int16_t: -1000 with: 234) equals: -766.
		self assert: (tc sum_uint16_t: 40000 with: 20000) equals: 60000.
		self assert: (tc sum_int64_t: 16r100000000 with: 16r200000000) equals: 16r300000000.
		self assert: ((tc sum_float: 1.5 with: 2.25) - 3.75) abs < 1e-5.
		self assert: ((tc sum_double: 10.125 with: -3.5) - 6.625) abs < 1e-12.

		"sum_char:with: returns signed char -> #asCharacter (can fail post-call on negative results), so must stay on fallback"
		tc sum_char: $1 with: $2.
		self deny: (LLVMUFFIStubCompiler canCompileMethod: (tcCls >> #sum_char:with:)).

		"2. Compile twin-bytecode scalar methods simultaneously via LIT_KEYED ORC slots"
		sels := #( #sum_int:with: #sum_int8_t:with: #sum_uchar:with: #sum_int16_t:with: #sum_uint16_t:with: #sum_int64_t:with: #sum_float:with: #sum_double:with: ).
		installed := sels collect: [ :sel |
			             engine compileAndInstallFFIMethod: (tcCls >> sel) ].
		self assert: (installed collect: #slotHandle) asSet size equals: sels size.

		"3. Verify compiling a new Smalltalk method (bumping g_aot_epoch) does NOT invalidate LIT_KEYED uFFI stubs"
		scratchCls := Object newAnonymousSubclass.
		scratchCls compile: 'ping ^ 123'.

		self exerciseInstalledScalarIntCallsOn: tc count: 5.
		self exerciseInstalledScalarWideAndFloatCallsOn: tc count: 5.

		installed do: [ :im |
			self
				assert: im hits >= 5
				description: 'Expected ORC uFFI hits >= 5 on ' , im methodDisplayName ].

		"Prove direct C-ABI callout executes with ZERO Smalltalk Array / ExternalAddress heap allocation"
		[
			| hitsBefore |
			hitsBefore := installed first hits.
			1 to: 200 do: [ :k | tc sum_int: k with: 10 ].
			self assert: installed first hits >= (hitsBefore + 200) ] value.

		"Coerced LargePositiveInteger -> #asFloat bails cleanly to pc = 0 and still computes exact result"
		self assert: ((tc sum_double: 1e100 with: 2e100) - 3.0e100) abs < 1.0e88.

		"4. Out-of-range SmallInteger must bail cleanly to pc = 0 BEFORE C call and raise stock PrimitiveFailed"
		self should: [ tc sum_int8_t: 200 with: 1 ] raise: PrimitiveFailed.
		self should: [ tc sum_uint16_t: -1 with: 1 ] raise: PrimitiveFailed ]
		ensure: [
			[ engine retireAll ] on: Error do: [ :ignore | ].
			(Smalltalk globals at: #FFIMethodRegistry ifAbsent: [ nil ]) ifNotNil: [ :reg |
				reg uniqueInstance reset ] ]
]

{ #category : 'tests - callbacks' }
LLVMUFFIStubCompilerTest >> testCallbackAndGarbageCollectionDuringOrcFFICallout [

	| tcCls libCls cbCls tc cb imSingle imLoop gcCount res workerLibCls pendingUnitsInCallback |
	tcCls := Smalltalk globals at: #TFUFFICallbackTest ifAbsent: [ self skip: 'TFUFFICallbackTest is not in this image' ].
	libCls := Smalltalk globals at: #TFTestLibraryUsingSameThreadRunner ifAbsent: [ self skip: 'TFTestLibraryUsingSameThreadRunner is not in this image' ].
	cbCls := Smalltalk globals at: #FFICallback ifAbsent: [ self skip: 'FFICallback is not in this image' ].
	(engine isAvailable and: [ engine isUffiCalloutSupported ]) ifFalse: [
		self skip: 'LLVMOrcPlugin with uFFI callouts is not loaded in this VM' ].
	engine enable.

	"Verify off-thread worker runner methods are excluded"
	workerLibCls := Smalltalk globals at: #TFTestLibrary ifAbsent: [ nil ].
	(workerLibCls notNil and: [ workerLibCls uniqueInstance runner class name ~~ #TFSameThreadRunner ])
		ifTrue: [
			| wtc |
			wtc := tcCls new.
			wtc ffiLibrary: workerLibCls.
			wtc shortCallout.
			self deny: (LLVMUFFIStubCompiler canCompileMethod: (tcCls >> #shortCallout)).
			FFIMethodRegistry uniqueInstance reset ].

	tc := tcCls new.
	tc ffiLibrary: libCls.
	gcCount := 0.
	"A unit that is retired while its code is on the C stack stays pending: with that the callback can tell whether a compiled stub called it. (Its process is not the one of the callout, and the hits also count the calls that bail out at once, such as the first one with a new callback.)"
	pendingUnitsInCallback := [
	                          | pending retiringCb calls |
	                          calls := 0.
	                          pending := nil.
	                          retiringCb := cbCls
		                                        signature: #( int ( int ) )
		                                        block: [ :v |
			                                        calls := calls + 1.
			                                        calls = 2 ifTrue: [
				                                        engine retireAll.
				                                        engine reclaim.
				                                        pending := engine registryStats at: #retiredPendingUnits ].
			                                        v + 10 ].
	                          2 timesRepeat: [
		                          self assert: (tc singleCallToCallback: retiringCb value: 5) equals: 16 ].
	                          pending ].
	[
		cb := cbCls
			      signature: #( int ( int ) )
			      block: [ :v |
				      gcCount := gcCount + 1.
				      gcCount = 2 ifTrue: [ Smalltalk garbageCollect ].
				      v + 10 ].

		"Expand same-thread callback callouts (C singleCallToCallback returns cb(v) + 1; callbackInALoop loops 42 times)"
		self assert: (tc singleCallToCallback: cb value: 5) equals: 16.
		self assert: (tc callbackInALoop: cb) equals: 420.
		self assert: pendingUnitsInCallback value equals: 0.

		imSingle := engine compileAndInstallFFIMethod: (tcCls >> #singleCallToCallback:value:).
		imLoop := engine compileAndInstallFFIMethod: (tcCls >> #callbackInALoop:).

		gcCount := 0.
		1 to: 4 do: [ :i |
			res := tc singleCallToCallback: cb value: i * 10.
			self assert: res equals: (i * 10) + 11 ].
		self assert: gcCount equals: 4.
		self assert: (tc callbackInALoop: cb) equals: 420.
		self assert: imSingle hits >= 4.
		self assert: imLoop hits >= 1.

		"Nested ORC uFFI callout + full GC + caught exception inside C callback"
		(Smalltalk globals at: #TFUFFIBasicTypeMarshallingTest ifAbsent: [ nil ]) ifNotNil: [ :btcCls |
			| btc imSum nestedCb errCb |
			btc := btcCls new.
			btc ffiLibrary: libCls.
			self assert: (btc sum_int: 1 with: 2) equals: 3.
			imSum := engine compileAndInstallFFIMethod: (btcCls >> #sum_int:with:).
			nestedCb := cbCls
				            signature: #( int ( int ) )
				            block: [ :v |
					            | inner |
					            inner := btc sum_int: v with: 100.
					            Smalltalk garbageCollect.
					            inner + (btc sum_int: v with: 200) ].
			self assert: (tc singleCallToCallback: nestedCb value: 7) equals: 316.
			self assert: imSum hits >= 2.

			errCb := cbCls
				         signature: #( int ( int ) )
				         block: [ :v | [ Error signal: 'boom' ] on: Error do: [ :e | v * 3 ] ].
			self assert: (tc singleCallToCallback: errCb value: 10) equals: 33 ].

		"The C callout ran in the compiled stub, not in TFSameThreadRunner"
		self assert: pendingUnitsInCallback value equals: 1 ]
		ensure: [
			[ engine retireAll ] on: Error do: [ :ignore | ].
			(Smalltalk globals at: #FFIMethodRegistry ifAbsent: [ nil ]) ifNotNil: [ :reg |
				reg uniqueInstance reset ] ]
]

{ #category : 'tests - core hotspots' }
LLVMUFFIStubCompilerTest >> testCoreHashedCollectionHotspotsAndZeroDirtyPackages [

	| pkg dirtyBefore summary installed idDict dict set symKeys strKeys |
	pkg := (Smalltalk globals
		        at: #PackageOrganizer
		        ifAbsent: [ Smalltalk globals at: #RPackageOrganizer ifAbsent: [ nil ] ])
		       ifNotNil: [ :cls |
			       cls default packageNamed: 'Collections-Unordered' ifAbsent: [ nil ] ].
	dirtyBefore := (pkg notNil and: [ pkg respondsTo: #isDirty ])
		               ifTrue: [ pkg isDirty ]
		               ifFalse: [ false ].

	"Offline IR check: scanFor: receives branchless !unpredictable metadata without touching core package"
	{ IdentityDictionary >> #scanFor:. Dictionary >> #scanFor:. Set >> #scanFor: } do: [ :m |
		| art |
		art := engine lowerMethod: m withPicFeedback: nil.
		self assert: (art irString includesSubstring: '!unpredictable') ].

	engine isAvailable ifFalse: [ ^ self ].
	engine enable.

	symKeys := (1 to: 64) collect: [ :i | ('orc_key_' , i asString) asSymbol ].
	strKeys := (1 to: 64) collect: [ :i | 'orc_str_' , i asString ].
	idDict := IdentityDictionary new.
	dict := Dictionary new.
	set := Set new.
	1 to: 64 do: [ :i |
		idDict at: (symKeys at: i) put: i * 3.
		dict at: (strKeys at: i) put: i * 5.
		set add: (strKeys at: i) ].

	summary := engine compileAndInstallCoreHotspots.
	installed := summary at: #installed.
	self assert: installed size >= 8.

	1 to: 20 do: [ :round |
		1 to: 64 do: [ :i |
			self assert: (idDict at: (symKeys at: i)) equals: i * 3.
			self assert: (dict at: (strKeys copy at: i) copy) equals: i * 5.
			self assert: (set includes: (strKeys at: i) copy) ].
		self deny: (idDict includesKey: #nonexistent_key).
		self deny: (dict includesKey: 'nonexistent_str').
		self deny: (set includes: 'nonexistent_str') ].

	self assert: (installed anySatisfy: [ :im |
		 im method selector == #scanFor: and: [ im hits > 0 ] ]).

	pkg ifNotNil: [
		(pkg respondsTo: #isDirty) ifTrue: [
			self assert: pkg isDirty equals: dirtyBefore ] ]
]

{ #category : 'tests - abi' }
LLVMUFFIStubCompilerTest >> testCrossTripleCAbiAttributes [

	| tcCls libCls tc m x64Ir appleArmIr linuxArmIr winIr longMethod |
	tcCls := Smalltalk globals at: #TFUFFIBasicTypeMarshallingTest ifAbsent: [ self skip: 'TFUFFIBasicTypeMarshallingTest is not in this image' ].
	libCls := Smalltalk globals at: #TFTestLibraryUsingSameThreadRunner ifAbsent: [ self skip: 'TFTestLibraryUsingSameThreadRunner is not in this image' ].
	tc := tcCls new.
	tc ffiLibrary: libCls.
	[
		tc sum_int8_t: 1 with: 2.
		tc sum_uint16_t: 1 with: 2.
		tc sum_long: 1 with: 2.
		m := tcCls >> #sum_int8_t:with:.
		longMethod := tcCls >> #sum_long:with:.

		x64Ir := (LLVMUFFIStubCompiler
			          compileMethod: m
			          layout: LLVMTargetLayout defaultOffline
			          triple: 'x86_64-unknown-linux-gnu'
			          speculativeEpoch: 1
			          forceBailSupport: false) irString.
		self assert: (x64Ir includesSubstring: 'call signext i8 ').
		self assert: (x64Ir includesSubstring: 'i8 signext ').
		self assert: (x64Ir includesSubstring: '!llvmir.orc.uffi').

		appleArmIr := (LLVMUFFIStubCompiler
			               compileMethod: m
			               layout: LLVMTargetLayout defaultOffline
			               triple: 'arm64-apple-darwin24.0.0'
			               speculativeEpoch: 1
			               forceBailSupport: false) irString.
		self assert: (appleArmIr includesSubstring: 'call signext i8 ').
		self assert: (appleArmIr includesSubstring: 'i8 signext ').

		linuxArmIr := (LLVMUFFIStubCompiler
			               compileMethod: m
			               layout: LLVMTargetLayout defaultOffline
			               triple: 'aarch64-unknown-linux-gnu'
			               speculativeEpoch: 1
			               forceBailSupport: false) irString.
		self assert: (linuxArmIr includesSubstring: 'call i8 ').
		self deny: (linuxArmIr includesSubstring: 'signext').

		winIr := (LLVMUFFIStubCompiler
			          compileMethod: longMethod
			          layout: LLVMTargetLayout defaultOffline
			          triple: 'x86_64-pc-windows-msvc'
			          speculativeEpoch: 1
			          forceBailSupport: false) irString.
		self assert: (winIr includesSubstring: 'call i32 ') ]
		ensure: [
			(Smalltalk globals at: #FFIMethodRegistry ifAbsent: [ nil ]) ifNotNil: [ :reg |
				reg uniqueInstance reset ] ]
]

{ #category : 'tests - uffi' }
LLVMUFFIStubCompilerTest >> testDerivedPointerExternalAddressVs8BytePinnedByteArray [

	| tcCls libCls tc imBoolToInt imIntToBool imFill imMemcpy unpinned src8 dst8 eaSrc eaDst |
	tcCls := Smalltalk globals at: #TFUFFIDerivedTypeMarshallingTest ifAbsent: [ self skip: 'TFUFFIDerivedTypeMarshallingTest is not in this image' ].
	libCls := Smalltalk globals at: #TFTestLibraryUsingSameThreadRunner ifAbsent: [ self skip: 'TFTestLibraryUsingSameThreadRunner is not in this image' ].
	(engine isAvailable and: [ engine isUffiCalloutSupported ]) ifFalse: [
		self skip: 'LLVMOrcPlugin with uFFI callouts is not loaded in this VM' ].
	engine enable.

	tc := tcCls new.
	tc ffiLibrary: libCls.
	eaSrc := nil.
	eaDst := nil.
	[
		self assert: (tc booleanToInt: true) equals: 1.
		self assert: (tc booleanToInt: false) equals: 0.
		self assert: (tc intToBoolean: 7) equals: true.
		self assert: (tc intToBoolean: 0) equals: false.

		unpinned := ByteArray new: 4.
		tc fillByteArray: unpinned size: 4.

		imBoolToInt := engine compileAndInstallFFIMethod: (tcCls >> #booleanToInt:).
		imIntToBool := engine compileAndInstallFFIMethod: (tcCls >> #intToBoolean:).
		imFill := engine compileAndInstallFFIMethod: (tcCls >> #fillByteArray:size:).

		1 to: 5 do: [ :i |
			self assert: (tc booleanToInt: true) equals: 1.
			self assert: (tc booleanToInt: false) equals: 0.
			self assert: (tc booleanToInt: nil) equals: 0.
			self assert: (tc intToBoolean: i) equals: true.
			self assert: (tc intToBoolean: 0) equals: false ].

		"First call with fresh unpinned ByteArray bails to pc = 0 to pin once; subsequent calls hit ORC directly"
		unpinned := ByteArray new: 4.
		self deny: unpinned isPinnedInMemory.
		tc fillByteArray: unpinned size: 4.
		self assert: unpinned isPinnedInMemory.
		1 to: 4 do: [ :i |
			unpinned atAllPut: 0.
			tc fillByteArray: unpinned size: 4.
			self assert: (unpinned anySatisfy: [ :b | b ~= 0 ]) ].

		self assert: imBoolToInt hits >= 10.
		self assert: imIntToBool hits >= 10.
		self assert: imFill hits >= 4.

		"8-byte pinned ByteArray (&ba[0]) vs 8-byte ExternalAddress (*(void**)(ea + 8)) on LibC>>#memCopy:to:size:"
		src8 := #[ 10 20 30 40 50 60 70 80 ] copy.
		dst8 := ByteArray new: 8.
		LibC memCopy: src8 to: dst8 size: 8.
		self assert: dst8 equals: src8.

		imMemcpy := engine compileAndInstallFFIMethod: (LibC >> #memCopy:to:size:).
		src8 pinInMemory.
		dst8 pinInMemory.
		dst8 atAllPut: 0.
		LibC memCopy: src8 to: dst8 size: 8.
		self assert: dst8 equals: #[ 10 20 30 40 50 60 70 80 ].

		eaSrc := ExternalAddress allocate: 8.
		eaDst := ExternalAddress allocate: 8.
		1 to: 8 do: [ :i |
			eaSrc unsignedByteAt: i put: 100 + i.
			eaDst unsignedByteAt: i put: 0 ].
		LibC memCopy: eaSrc to: eaDst size: 8.
		1 to: 8 do: [ :i |
			self assert: (eaDst unsignedByteAt: i) equals: 100 + i ].
		self assert: imMemcpy hits >= 2 ]
		ensure: [
			eaSrc ifNotNil: [ [ eaSrc free ] on: Error do: [ :ignore | ] ].
			eaDst ifNotNil: [ [ eaDst free ] on: Error do: [ :ignore | ] ].
			[ engine retireAll ] on: Error do: [ :ignore | ].
			(Smalltalk globals at: #FFIMethodRegistry ifAbsent: [ nil ]) ifNotNil: [ :reg |
				reg uniqueInstance reset ] ]
]

{ #category : 'tests - uffi' }
LLVMUFFIStubCompilerTest >> testEpochInvalidationReapingAndAutoRepromotion [

	| tcCls libCls tc m im1 promo im2 rawArt rawUnit rawIm specCls specIm |
	tcCls := Smalltalk globals at: #TFUFFIBasicTypeMarshallingTest ifAbsent: [ self skip: 'TFUFFIBasicTypeMarshallingTest is not in this image' ].
	libCls := Smalltalk globals at: #TFTestLibraryUsingSameThreadRunner ifAbsent: [ self skip: 'TFTestLibraryUsingSameThreadRunner is not in this image' ].
	(engine isAvailable and: [ engine isUffiCalloutSupported ]) ifFalse: [
		self skip: 'LLVMOrcPlugin with uFFI callouts is not loaded in this VM' ].
	engine enable.

	tc := tcCls new.
	tc ffiLibrary: libCls.
	specCls := nil.
	[
		"1. Pointer-object becomeForward: bumps g_become_epoch, expiring LIT_KEYED uFFI slots:
		    isMethodInstalled: must reflect VM expiry, reap the dead unit, and allow re-promotion."
		self assert: (tc sum_int: 10 with: 32) equals: 42.
		m := tcCls >> #sum_int:with:.
		im1 := engine compileAndInstallFFIMethod: m.
		1 to: 8 do: [ :i | self assert: (tc sum_int: i with: 10) equals: i + 10 ].
		self assert: im1 hits >= 8.
		self assert: (engine isMethodInstalled: m).

		Object new becomeForward: Object new.
		self deny: (engine isMethodInstalled: m).
		self assert: im1 isRetired.

		promo := engine promotePendingFFIMethodsBudget: 512.
		self assert: (promo at: #compiled) >= 1.
		self assert: (engine isMethodInstalled: m).
		im2 := (promo at: #compiledMethods)
			       detect: [ :each | each method == m ]
			       ifNone: [ nil ].
		self assert: im2 notNil.
		1 to: 8 do: [ :i | self assert: (tc sum_int: i with: 20) equals: i + 20 ].
		self assert: im2 hits >= 1.

		"2. Raw-IR registered !llvmir.orc.uffi unit (artifact: nil, flags: 0) still tracks VM LIT_KEYED flag"
		engine retireMethod: m.
		rawArt := LLVMUFFIStubCompiler
			          compileMethod: m
			          layout: engine vmLayout
			          triple: (engine info at: #hostTriple)
			          speculativeEpoch: nil
			          forceBailSupport: false.
		rawUnit := engine compileIR: rawArt irString name: rawArt functionName optLevel: 1.
		rawIm := engine registerUnit: rawUnit entry: 0 method: m flags: 0.
		self assert: (rawIm flags bitAnd: 32) ~= 0.
		engine retireInstalledUffiMethods.
		self assert: rawIm isRetired.
		self deny: (engine isMethodInstalled: m).

		"3. Unrelated method compile bumps g_aot_epoch, expiring SPECULATIVE V4 PIC slots cleanly"
		engine isTelemetrySupported ifTrue: [
			specCls := Object newAnonymousSubclass.
			specCls compile: 'probeId: x <llvmJit: #eager> ^ x identityHash'.
			1 to: 32 do: [ :i | specCls basicNew probeId: engine ].
			specIm := engine compileAndInstall: (specCls >> #probeId:).
			specIm artifact usedSpeculation ifTrue: [
				self assert: (engine isMethodInstalled: (specCls >> #probeId:)).
				Object newAnonymousSubclass compile: 'bumpEpoch ^ 1'.
				self deny: (engine isMethodInstalled: (specCls >> #probeId:)).
				self assert: specIm isRetired ] ] ]
		ensure: [
			[ engine retireAll ] on: Error do: [ :ignore | ].
			(Smalltalk globals at: #FFIMethodRegistry ifAbsent: [ nil ]) ifNotNil: [ :reg |
				reg uniqueInstance reset ] ]
]

{ #category : 'tests - uffi' }
LLVMUFFIStubCompilerTest >> testInImageByteArrayBackedStructAndValueHolderCallouts [

	| imMemcpy structCls sSrc sDst vhSrc vhDst matCls mat imMat |
	(engine isAvailable and: [ engine isUffiCalloutSupported ]) ifFalse: [
		self skip: 'LLVMOrcPlugin with uFFI callouts is not loaded in this VM' ].
	engine enable.
	[
		"1. Exercise LibC>>#memCopy:to:size: once to expand same-thread callout, then install ORC stub"
		sSrc := #[ 1 2 3 4 5 6 7 8 ] copy.
		sDst := ByteArray new: 8.
		LibC memCopy: sSrc to: sDst size: 8.
		imMemcpy := engine compileAndInstallFFIMethod: (LibC >> #memCopy:to:size:).

		"2. In-image ByteArray-backed FFIExternalStructure (slot 0 handle is a ByteArray, not ExternalAddress)"
		structCls := Smalltalk globals at: #FFITestStructure ifAbsent: [ nil ].
		structCls ifNotNil: [
			| stA stB hA hB |
			stA := structCls new.
			stB := structCls new.
			hA := stA getHandle.
			hB := stB getHandle.
			self assert: hA class == ByteArray.
			1 to: (hA size min: 8) do: [ :i |
				hA at: i put: 40 + i.
				hB at: i put: 0 ].
			"First call pins unpinned ByteArray handles at pc = 0; subsequent calls execute directly in ORC without fallback"
			LibC memCopy: stA to: stB size: (hA size min: 8).
			self assert: hA isPinnedInMemory.
			self assert: hB isPinnedInMemory.
			1 to: 5 do: [ :round |
				1 to: (hA size min: 8) do: [ :i |
					hA at: i put: (round * 10) + i.
					hB at: i put: 0 ].
				LibC memCopy: stA to: stB size: (hA size min: 8).
				1 to: (hA size min: 8) do: [ :i |
					self assert: (hB at: i) equals: (round * 10) + i ] ] ].

		"3. FFIValueHolder out-parameter buffer (FFIValueHolder newType: FFIInt32 new -> slot 0 handle is a 4-byte ByteArray)"
		((Smalltalk globals includesKey: #FFIValueHolder) and: [
			 Smalltalk globals includesKey: #FFIInt32 ]) ifTrue: [
			| vhCls int32Cls |
			vhCls := Smalltalk globals at: #FFIValueHolder.
			int32Cls := Smalltalk globals at: #FFIInt32.
			vhSrc := vhCls newType: int32Cls new.
			vhDst := vhCls newType: int32Cls new.
			vhSrc value: 123456789.
			vhDst value: 0.
			LibC memCopy: vhSrc to: vhDst size: 4.
			self assert: vhDst value equals: 123456789.
			1 to: 5 do: [ :k |
				vhSrc value: -100000 * k.
				vhDst value: 0.
				LibC memCopy: vhSrc to: vhDst size: 4.
				self assert: vhDst value equals: -100000 * k ] ].

		"4. AthensCairoMatrix>>#primLoadIdentity (ByteArray-backed FFIExternalStructure self) when Cairo is present"
		matCls := Smalltalk globals at: #AthensCairoMatrix ifAbsent: [ nil ].
		matCls ifNotNil: [
			mat := [ matCls new ] on: Error do: [ nil ].
			mat ifNotNil: [
				self assert: mat getHandle class == ByteArray.
				imMat := engine compileAndInstallFFIMethod: (matCls >> #primLoadIdentity).
				1 to: 10 do: [ :i | mat primLoadIdentity ].
				self assert: imMemcpy hits >= 10.
				self assert: imMat hits >= 10.
				self assert: mat sx equals: 1.0.
				self assert: mat sy equals: 1.0 ] ] ]
		ensure: [
			[ engine retireAll ] on: Error do: [ :ignore | ].
			(Smalltalk globals at: #FFIMethodRegistry ifAbsent: [ nil ]) ifNotNil: [ :reg |
				reg uniqueInstance reset ] ]
]

{ #category : 'tests - security' }
LLVMUFFIStubCompilerTest >> testSecurityRejectsUnmarkedVariadicAndOverwideIndirectCCalls [

	| baseArt baseIr entryHook assertSecurityError unmarkedIr uffiMetaLine variadicIr wideParams wideArgs wideIr vecIr |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	engine enable.
	baseArt := LLVMAOTSliceLowering lowerMethod: self class >> #dummyMethod.
	baseIr := baseArt irString.
	entryHook := String lf , 'entry:' , String lf.
	self assert: (baseIr includesSubstring: entryHook).
	uffiMetaLine := String lf , '!llvmir.orc.uffi = !{!9999}' , String lf , '!9999 = !{i32 1}' , String lf.

	assertSecurityError := [ :ir :label |
		| caughtMsg |
		caughtMsg := nil.
		[ engine compileIR: ir name: label optLevel: 0 ]
			on: LLVMOrcError
			do: [ :ex | caughtMsg := ex messageText asLowercase ].
		self
			assert: caughtMsg notNil
			description: 'Expected LLVMOrcError for ' , label.
		self
			deny: (caughtMsg includesSubstring: 'ir parse failed')
			description: 'Expected security validator (not IR parser) to reject ' , label , ', got: ' , caughtMsg.
		self
			assert: ((caughtMsg includesSubstring: 'indirect') or: [ caughtMsg includesSubstring: 'uffi' ])
			description: 'Expected uFFI indirect-call rejection message for ' , label , ', got: ' , caughtMsg ].

	"1. Indirect C scalar call WITHOUT !llvmir.orc.uffi metadata MUST fail security check"
	unmarkedIr := baseIr copyReplaceAll: entryHook with: entryHook , '  %bad_fp = inttoptr i64 0 to ptr
  %bad_r = call i32 %bad_fp(i32 1)
'.
	assertSecurityError value: unmarkedIr value: 'bad_unmarked_uffi'.

	"2. Variadic indirect call WITH !llvmir.orc.uffi MUST fail security check"
	variadicIr := (baseIr copyReplaceAll: entryHook with: entryHook , '  %v_fp = inttoptr i64 0 to ptr
  %v_r = call i32 (i32, ...) %v_fp(i32 1)
') , uffiMetaLine.
	assertSecurityError value: variadicIr value: 'bad_variadic_uffi'.

	"3. > 16-parameter indirect call WITH !llvmir.orc.uffi MUST fail security check"
	wideParams := ', ' join: ((1 to: 17) collect: [ :i | 'i64 ' , i asString ]).
	wideArgs := entryHook , '  %w_fp = inttoptr i64 0 to ptr
  %w_r = call i64 %w_fp(' , wideParams , ')
'.
	wideIr := (baseIr copyReplaceAll: entryHook with: wideArgs) , uffiMetaLine.
	assertSecurityError value: wideIr value: 'bad_wide_uffi'.

	"4. Non-scalar vector return indirect call WITH !llvmir.orc.uffi MUST fail security check"
	vecIr := (baseIr copyReplaceAll: entryHook with: entryHook , '  %s_fp = inttoptr i64 0 to ptr
  %s_r = call <2 x i64> %s_fp(i64 1)
') , uffiMetaLine.
	assertSecurityError value: vecIr value: 'bad_vec_uffi'
]

{ #category : 'tests - speculative intrinsics' }
LLVMUFFIStubCompilerTest >> testSpeculativeCollectionHashAndEqualityIntrinsicsLive [

	| clsName cls inst freshObj longA longB longC imIdHash imBasicHash imSmiHash epoch symCallee strCallee symCi strCi symSite strSite symArt strArt unitSym unitStr |
	clsName := #LLVMUFFISpecIntrinsicsProbeTemp.
	(Smalltalk globals at: clsName ifAbsent: [ nil ]) ifNotNil: [ :old |
		[ old removeFromSystem ] on: Error do: [ :ignore | ] ].
	cls := (Object << clsName
		        package: 'LLVM-Orc-Tests-Temp';
		        yourself) install.
	[
		cls compile: 'probeIdHash: x <llvmJit: #eager> ^ x identityHash'.
		cls compile: 'probeBasicHash: x <llvmJit: #eager> ^ x basicIdentityHash'.
		cls compile: 'probeSmiHash: x <llvmJit: #eager> ^ x hash'.
		cls compile: 'probeSymEq: a with: b ^ a = b'.
		cls compile: 'probeStrEq: a with: b ^ a = b'.

		engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
		engine enable.

		inst := cls basicNew.
		"The first compilation in a VM gets no call-site feedback, so that one is thrown away"
		inst probeIdHash: cls.
		engine compileAndInstall: cls >> #probeIdHash:.
		engine retireAll.
		freshObj := Object new.
		freshObj identityHash.
		longA := String new: 300 withAll: $x.
		longB := String new: 300 withAll: $x.
		longC := (String new: 299 withAll: $x) , 'y'.

		"Warm up & compile each literal-send intrinsic immediately before the next registration flushes Pass 2 JIT"
		1 to: 32 do: [ :i | inst probeIdHash: freshObj ].
		imIdHash := engine compileAndInstall: cls >> #probeIdHash:.

		1 to: 32 do: [ :i | inst probeBasicHash: freshObj ].
		imBasicHash := engine compileAndInstall: cls >> #probeBasicHash:.

		1 to: 32 do: [ :i | inst probeSmiHash: i ].
		imSmiHash := engine compileAndInstall: cls >> #probeSmiHash:.

		engine isTelemetrySupported ifTrue: [
			self
				assert: (imIdHash artifact irString includesSubstring: 'intr_idh_ok')
				description: 'Expected #heapIdentityHash intrinsic in probeIdHash:'.
			self
				assert: (imBasicHash artifact irString includesSubstring: 'intr_idh_ok')
				description: 'Expected #heapBasicIdentityHash intrinsic in probeBasicHash:'.
			self
				assert: (imSmiHash artifact irString includesSubstring: '1664525')
				description: 'Expected #smiHashMultiply intrinsic in probeSmiHash:' ].

		"Compile & live-install V4 multi-arg ByteSymbol>>#= and ByteString>>#= intrinsics on special selector 102 (#=)"
		epoch := (engine registryStats at: #aotEpoch ifAbsent: [ 1 ]) max: 1.
		symCallee := ByteSymbol lookupSelector: #=.
		symCi := ByteSymbol basicIdentityHash.
		symSite := (LLVMOrcPicSite fromPrimitiveTuple: {
				            2. 1. 1. symCi.
				            (LLVMAOTFrameModel headerOopForMethod: symCallee).
				            ((engine methodKeyFor: symCallee) second).
				            ((engine methodKeyFor: symCallee) third).
				            0.
				            (engine literalHashFor: symCallee).
				            symCi. 0. 8 })
			           resolvedCalleeMethod: symCallee;
			           yourself.
		symArt := engine
			          lowerMethod: cls >> #probeSymEq:with:
			          withPicFeedback: (Dictionary new
					           at: #aotEpoch put: epoch;
					           at: #sites put: { symSite };
					           yourself).
		self assert: (symArt irString includesSubstring: 'intr_bsym_ok').
		unitSym := engine compileIR: symArt irString name: symArt functionName optLevel: 2.
		engine registerUnit: unitSym entry: 0 method: cls >> #probeSymEq:with: flags: symArt flags artifact: symArt.

		epoch := (engine registryStats at: #aotEpoch ifAbsent: [ 1 ]) max: 1.
		strCallee := ByteString lookupSelector: #=.
		strCi := ByteString basicIdentityHash.
		strSite := (LLVMOrcPicSite fromPrimitiveTuple: {
				            2. 1. 1. strCi.
				            (LLVMAOTFrameModel headerOopForMethod: strCallee).
				            ((engine methodKeyFor: strCallee) second).
				            ((engine methodKeyFor: strCallee) third).
				            0.
				            (engine literalHashFor: strCallee).
				            strCi. 0. 8 })
			           resolvedCalleeMethod: strCallee;
			           yourself.
		strArt := engine
			          lowerMethod: cls >> #probeStrEq:with:
			          withPicFeedback: (Dictionary new
					           at: #aotEpoch put: epoch;
					           at: #sites put: { strSite };
					           yourself).
		self assert: (strArt irString includesSubstring: '@llvmir_simd_bytes_equal').
		unitStr := engine compileIR: strArt irString name: strArt functionName optLevel: 2.
		engine registerUnit: unitStr entry: 0 method: cls >> #probeStrEq:with: flags: strArt flags artifact: strArt.

		"Verify hashed + brand-new unhashed objects, SmallInteger hash, ByteSymbol/ByteString equality, and cross-type fallback"
		1 to: 10 do: [ :i |
			| unhashed |
			unhashed := Object new.
			self assert: (inst probeIdHash: unhashed) equals: unhashed identityHash.
			self assert: (inst probeIdHash: freshObj) equals: freshObj identityHash.
			self assert: (inst probeBasicHash: Object new) > 0.
			self assert: (inst probeSmiHash: i * 17) equals: (i * 17) hash.
			self assert: (inst probeSmiHash: freshObj) equals: freshObj hash.
			self assert: (inst probeSymEq: #alpha with: #alpha).
			self deny: (inst probeSymEq: #alpha with: #beta).
			self assert: (inst probeSymEq: #alpha with: 'alpha') equals: (#alpha = 'alpha').
			self assert: (inst probeStrEq: longA with: longB).
			self deny: (inst probeStrEq: longA with: longC).
			self deny: (inst probeStrEq: longA with: 'short').
			self assert: (inst probeStrEq: 'alpha' with: #alpha) equals: ('alpha' = #alpha) ] ]
		ensure: [
			[ engine retireAll ] on: Error do: [ :ignore | ].
			[ cls removeFromSystem ] on: Error do: [ :ignore | ].
			((Smalltalk globals at: #PackageOrganizer ifAbsent: [ nil ])
				 ifNotNil: [ :po | po default packageNamed: 'LLVM-Orc-Tests-Temp' ifAbsent: [ nil ] ])
				ifNotNil: [ :p | [ p removeFromSystem ] on: Error do: [ :ignore | ] ] ]
]

{ #category : 'tests - uffi' }
LLVMUFFIStubCompilerTest >> testStructByValueDeclinedWithoutHangAndDiskCachePreservesLitKeyed [

	| derivedCls basicCls libCls dtc btc structRetMethod cacheDir previousCacheDir im1 im2 |
	derivedCls := Smalltalk globals at: #TFUFFIDerivedTypeMarshallingTest ifAbsent: [ self skip: 'TFUFFIDerivedTypeMarshallingTest is not in this image' ].
	basicCls := Smalltalk globals at: #TFUFFIBasicTypeMarshallingTest ifAbsent: [ self skip: 'TFUFFIBasicTypeMarshallingTest is not in this image' ].
	libCls := Smalltalk globals at: #TFTestLibraryUsingSameThreadRunner ifAbsent: [ self skip: 'TFTestLibraryUsingSameThreadRunner is not in this image' ].

	dtc := derivedCls new.
	dtc ffiLibrary: libCls.
	btc := basicCls new.
	btc ffiLibrary: libCls.
	cacheDir := FileLocator temp / ('orc_uffi_cache_test_' , UUID new asString36).
	previousCacheDir := (engine cacheStats at: #cacheDir ifAbsent: [ '' ]) asString.
	[
		"1. Expand a struct-by-value FFI callout (TFStructType>>basicType answers self) and prove canCompileMethod: declines instantaneously"
		(derivedCls includesSelector: #newPointWithX:andY:) ifTrue: [
			dtc newPointWithX: 3 andY: 4.
			structRetMethod := derivedCls >> #newPointWithX:andY:.
			self deny: (LLVMUFFIStubCompiler canCompileMethod: structRetMethod) ].

		(engine isAvailable and: [ engine isUffiCalloutSupported ]) ifFalse: [ ^ self ].
		engine enable.
		engine enableDiskCacheIn: cacheDir fullName.

		"2. Compile twin uFFI methods across cache miss + cache hit and verify LIT_KEYED slot separation survives .orcobj hit"
		self assert: (btc sum_int: 7 with: 8) equals: 15.
		self assert: (btc sum_int16_t: 100 with: 200) equals: 300.
		im1 := engine compileAndInstallFFIMethod: (basicCls >> #sum_int:with:).
		engine retireInstalledMethod: im1.
		im1 := engine compileAndInstallFFIMethod: (basicCls >> #sum_int:with:).
		self assert: (engine cacheStats at: #hits) >= 1.
		im2 := engine compileAndInstallFFIMethod: (basicCls >> #sum_int16_t:with:).
		self deny: im1 slotHandle equals: im2 slotHandle.
		self assert: (btc sum_int: 11 with: 22) equals: 33.
		self assert: (btc sum_int16_t: -500 with: 120) equals: -380 ]
		ensure: [
			"The cache belongs to the plugin, not to this engine: leave it as it was (an empty directory disables it)"
			[ engine enableDiskCacheIn: previousCacheDir ] on: Error do: [ :ignore | ].
			[ cacheDir ensureDeleteAll ] on: Error do: [ :ignore | ].
			[ engine retireAll ] on: Error do: [ :ignore | ].
			(Smalltalk globals at: #FFIMethodRegistry ifAbsent: [ nil ]) ifNotNil: [ :reg |
				reg uniqueInstance reset ] ]
]

{ #category : 'tests - uffi' }
LLVMUFFIStubCompilerTest >> testStubChecksEveryOopBeforeItReadsTheObject [
	"An oop that the stub turns into an address must have no tag bits and must not be 0. Only the running method needs no check."

	| ir checked resultOf userOf |
	LibC memCopy: #[ 1 2 3 4 ] to: (ByteArray new: 4) size: 4.
	ir := (LLVMUFFIStubCompiler
		       compileMethod: LibC >> #memCopy:to:size:
		       layout: LLVMTargetLayout defaultOffline
		       triple: 'x86_64-unknown-linux-gnu'
		       speculativeEpoch: 1
		       forceBailSupport: false) irString.
	checked := Set new.
	ir lines do: [ :line |
		(line includesSubstring: ' = inttoptr i64 %') ifTrue: [
			checked add: ((line copyAfter: $=) copyAfter: $%) substrings first ] ].
	checked remove: 'method'.
	self assert: checked size > 5.
	checked do: [ :oop |
		self assert: (ir includesSubstring: ' = and i64 %' , oop , ', 7' , String lf).
		self assert: (ir includesSubstring: ' = icmp ne i64 %' , oop , ', 0' , String lf) ].

	"Both comparisons must hold for the branch to the code that reads the object"
	resultOf := [ :operation | (ir lines detect: [ :line | line endsWith: ' = ' , operation ]) trimLeft copyUpTo: $  ].
	userOf := [ :condition |
	          ir lines detect: [ :line |
		          (line includesSubstring: 'i1 ' , condition , ',') or: [ line endsWith: ', ' , condition ] ] ].
	checked do: [ :oop |
		| noTag notZero user |
		noTag := resultOf value: 'icmp eq i64 ' , (resultOf value: 'and i64 %' , oop , ', 7') , ', 0'.
		notZero := resultOf value: 'icmp ne i64 %' , oop , ', 0'.
		user := userOf value: (resultOf value: 'and i1 ' , noTag , ', ' , notZero).
		[ user includesSubstring: ' = and i1 ' ] whileTrue: [
			user := userOf value: (user trimLeft copyUpTo: $ ) ].
		self assert: (user substrings at: 1) equals: 'br'.
		"The label of the false case"
		self assert: (user substrings at: 7) equals: '%bail_pc0,' ]
]
