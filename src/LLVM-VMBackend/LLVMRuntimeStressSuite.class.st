"
Adversarial runtime hardening stress suite for Pharo's Unified LLVM-IR VM
(Pass 1 Interpreter + Pass 2 Copy-and-Patch JIT + Pass 3 Offline AOT +
Stage 3 SIMD primitives), replacing the former Python tool `stress_runtime.py`
with zero Python dependency.

Covers all 16 release-VM adversarial stress cases (`s1`..`s16`):
  1. `s1_fork_memfd_atfork_isolation`: real OS `fork()` from inside a hot
     JIT-compiled method + grandchild fork-of-fork + concurrent parent/child
     arena flush and dynamic recompilation.
  2. `s2_mega_pic_super_invalidation`: 16-way polymorphic/megamorphic &
     super-send PIC invalidation across dynamic recompilation, `removeSelector:`,
     and `becomeForward:`.
  3. `s3_retmap_unwind_exceptions_nlr_terminate`: deep `ReturnMap` GC +
     `flushCache`, non-local returns (`ensure:` & `ifCurtailed:`), resumable
     exceptions (`resume:` / `return:`), `thisContext` marriage, and
     `Process>>terminate`.
  4. `s4_gc_become_scavenge_storm`: `elementsExchangeIdentityWith:`, FullGC,
     scavenge, and `becomeForward:` storm on live JIT receivers.
  5. `s5_ffi_callback_reentrant_jit`: LibC `qsort` re-entrant `FFICallback`
     into JIT Smalltalk comparator with mid-callback scavenge and exception
     handling.
  6. `s6_simd_immutability_and_tails`: Stage 3 SIMD primitives across all
     alignment/tail lengths, overlapping forward copy semantics, `Float32Array`,
     and `ModificationForbidden` read-only guards.
  7. `s7_rsb_self_mutating_method_inval`: hot JIT method mutating its own next
     SistaV1 bytecode via primitive 61 (`CompiledMethod>>at:put:`) mid-frame.
  8. `s8_bytesymbol_pin_and_mega_cache`: `ByteSymbol>>pinInMemory`
     (`BecameSymbolFlag`) flushes the megamorphic cache; pinning plain data does not.
  9. `s9_bulk_become_method_and_class`: bulk `elementsForwardIdentityTo:copyHash:`
     on live class and `CompiledMethod` verified immediately before and after GC.
 10. `s10_arena_flush_with_aot_entries`: fills and flushes the Pass 2 code arena while
     `methodCache` entries of Pass 3 methods hold code compiled by Pass 2.
 11. `s11_object_as_method`: an object that is not a `CompiledMethod` in a method
     dictionary (`run:with:in:`), sent from JIT code.
 12. `s12_aot_recursion_limit_jit_resume`: Pass 3 code at its recursion limit ends in a
     runtime operation that resumes in Pass 2 code.
 13. `s13_bitblt_count_of_empty_rectangle`: rule 32 of BitBlt on an empty rectangle, after a
     count and a 32-bit copy that the VM does without the plugin.
 14. `s14_plain_become`: `become:` of ordinary objects, which keeps the code of Pass 2: literals,
     associations, clean closures, the target of super sends, objects as methods, method dictionaries.
 15. `s15_perform_and_accessors`: `perform:` with 0 to 3 arguments, with methods, primitives,
     blocks and objects as targets, and the accessors of up to 300 instance variables.
 16. `s16_bitblt_rules_match_plugin`: the same `copyBits` done by the VM and by the plugin,
     15000 times with random rectangles.

`LLVMIR_JIT_ARENA_KB` (see docs/LLVMIRInstructionRepresentation.md) makes the arena smaller,
so that every case flushes it many times.
"
Class {
	#name : 'LLVMRuntimeStressSuite',
	#superclass : 'Object',
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'accessing' }
LLVMRuntimeStressSuite class >> caseNames [

	^ self new caseNames
]

{ #category : 'accessing' }
LLVMRuntimeStressSuite class >> caseSpecs [

	^ self new caseSpecs
]

{ #category : 'constants' }
LLVMRuntimeStressSuite class >> sentinelPrefix [

	^ 'STRESS_OK:'
]

{ #category : 'private - specs' }
LLVMRuntimeStressSuite >> buildExactSpecNamed: nameString passToken: passTokenString body: bodyString [

	| sentinel fullCode spec |
	sentinel := self class sentinelPrefix , passTokenString.
	fullCode := String streamContents: [ :ws |
		ws
			nextPutAll: bodyString trimRight;
			lf;
			nextPutAll: 'Stdio stdout nextPutAll: ''';
			nextPutAll: sentinel;
			nextPutAll: '''; lf; flush.';
			lf;
			nextPut: $';
			nextPutAll: sentinel;
			nextPut: $';
			lf ].
	spec := Dictionary new.
	spec at: 'name' put: nameString.
	spec at: 'sentinel' put: sentinel.
	spec at: 'sentinelMode' put: #exact.
	spec at: 'env' put: self defaultCaseEnv.
	spec at: 'code' put: fullCode.
	^ spec
]

{ #category : 'accessing' }
LLVMRuntimeStressSuite >> caseNames [

	^ self caseSpecs collect: [ :spec | spec at: 'name' ]
]

{ #category : 'specs - cases' }
LLVMRuntimeStressSuite >> caseS1ForkMemfdAtforkIsolationSpec [

	^ self
		  buildExactSpecNamed: 's1_fork_memfd_atfork_isolation'
		  passToken: 'PASS_S1_FORK_4_ROUNDS'
		  body: '| forkCls libcCls libc ok |
"Compile a hot helper class whose methods get JIT-compiled before fork()"
forkCls := (Object << #LLVMIRForkProbe
	slots: { #acc };
	package: ''Unclassified'') install.
forkCls compile: ''init acc := 0''.
forkCls compile: ''hotLoop: n
	| s |
	s := 0.
	1 to: n do: [ :i | s := s + (i * 3 - 1) ].
	acc := acc + s.
	^ s''.
forkCls compile: ''forkFromJit: libcObj doFork: doFork
	| p st csum |
	csum := self hotLoop: 50.
	doFork ifFalse: [ ^ csum ].
	csum := self hotLoop: 200.
	p := libcObj primFork.
	p < 0 ifTrue: [ self error: ''''fork() failed'''' ].
	p = 0 ifTrue: [
		| grandP grandSt cls |
		(self hotLoop: 200) = csum ifFalse: [ libcObj primExit: 11 ].
		Smalltalk garbageCollect.
		Object flushCache.
		cls := (Object << #LLVMIRChildDyn slots: #(); package: ''''Unclassified'''') install.
		cls compile: ''''compute: k | x | x := 0. 1 to: k do: [:j | x := x + (j * 7)]. ^ x''''.
		((cls new compute: 300) = (7 * 300 * 301 // 2)) ifFalse: [ libcObj primExit: 12 ].
		grandP := libcObj primFork.
		grandP < 0 ifTrue: [ libcObj primExit: 16 ].
		grandP = 0 ifTrue: [
			Smalltalk garbageCollect.
			Object flushCache.
			((cls new compute: 250) = (7 * 250 * 251 // 2)) ifFalse: [ libcObj primExit: 13 ].
			((self hotLoop: 200) = csum) ifFalse: [ libcObj primExit: 14 ].
			libcObj primExit: 77 ].
		grandSt := ByteArray new: 4.
		[ (libcObj primWaitPid: grandP status: grandSt options: 0) < 0 ] whileTrue: [ ].
		((grandSt unsignedLongAt: 1) bitAnd: 16rFFFF) = (77 bitShift: 8)
			ifFalse: [ libcObj primExit: 15 ].
		libcObj primExit: 42 ].
	Smalltalk garbageCollect.
	Object flushCache.
	(self hotLoop: 200) = csum ifFalse: [ self error: ''''parent hotLoop mismatch'''' ].
	st := ByteArray new: 4.
	[ (libcObj primWaitPid: p status: st options: 0) < 0 ] whileTrue: [ ].
	^ (st unsignedLongAt: 1) bitAnd: 16rFFFF''.

libcCls := (Object << #LLVMIRLibCProbe
	slots: #();
	package: ''Unclassified'') install.
libcCls compile: ''primFork ^ self ffiCall: #(int fork()) library: LibC''.
libcCls compile: ''primExit: code ^ self ffiCall: #(void _exit(int code)) library: LibC''.
libcCls compile: ''primWaitPid: pid status: buf options: opts ^ self ffiCall: #(int waitpid(int pid, void *buf, int opts)) library: LibC''.

libc := libcCls new.
ok := true.
1 to: 4 do: [ :round |
	| probe st |
	probe := forkCls new init.
	1 to: 200 do: [ :k | probe forkFromJit: libc doFork: false ].
	st := probe forkFromJit: libc doFork: true.
	st = (42 bitShift: 8) ifFalse: [
		self error: ''fork round '' , round printString , '' bad child status: '' , st printString ] ].'
]

{ #category : 'specs - cases' }
LLVMRuntimeStressSuite >> caseS2MegaPicSuperInvalidationSpec [

	^ self
		  buildExactSpecNamed: 's2_mega_pic_super_invalidation'
		  passToken: 'PASS_S2_MEGA_PIC_SUPER'
		  body: '| base subs objs sum1 sum2 sum3 |
base := (Object << #LLVMIRMegaBase slots: { #v }; package: ''Unclassified'') install.
base compile: ''v: x v := x''.
base compile: ''poly ^ v + 1''.
base compile: ''superCall ^ self poly * 2''.
base compile: ''dispatchAll: arr
	| s |
	s := 0.
	1 to: arr size do: [ :i | s := s + (arr at: i) superCall ].
	^ s''.

subs := (1 to: 16) collect: [ :k |
	| c |
	c := (base << (#LLVMIRMegaSub , k printString) asSymbol slots: #(); package: ''Unclassified'') install.
	c compile: ''poly ^ v + '' , k printString.
	c compile: ''superCall ^ super superCall + '' , (k * 10) printString.
	c ].

objs := (1 to: 16) collect: [ :k | (subs at: k) new v: k; yourself ].
1 to: 300 do: [ :i | sum1 := base new dispatchAll: objs ].
sum1 = 1904 ifFalse: [ self error: ''sum1='' , sum1 printString ].

base compile: ''poly ^ v + 100''.
1 to: 16 by: 2 do: [ :k |
	(subs at: k) compile: ''poly ^ super poly + '' , k printString ].
1 to: 200 do: [ :i | sum2 := base new dispatchAll: objs ].
sum2 = 3504 ifFalse: [ self error: ''sum2='' , sum2 printString ].

2 to: 16 by: 2 do: [ :k |
	(subs at: k) removeSelector: #poly ].
Smalltalk garbageCollect.
1 to: 200 do: [ :i | sum3 := base new dispatchAll: objs ].
sum3 = 4960 ifFalse: [ self error: ''sum3='' , sum3 printString ].

(objs at: 2) becomeForward: ((subs at: 1) new v: 2; yourself).
(objs at: 4) becomeForward: ((subs at: 3) new v: 4; yourself).
Smalltalk garbageCollectMost.
sum3 := base new dispatchAll: objs.
sum3 = 4948 ifFalse: [ self error: ''sum3_after_become='' , sum3 printString ].'
]

{ #category : 'specs - cases' }
LLVMRuntimeStressSuite >> caseS3RetmapUnwindExceptionsNlrTerminateSpec [

	^ self
		  buildExactSpecNamed: 's3_retmap_unwind_exceptions_nlr_terminate'
		  passToken: 'PASS_S3_RETMAP_UNWIND'
		  body: '| cls inst nlrRes curtailRes exRes termOk |
cls := (Object << #LLVMIRRetMapProbe slots: { #ensures }; package: ''Unclassified'') install.
cls compile: ''init ensures := 0''.
cls compile: ''ensures ^ ensures''.
cls compile: ''deepFlush: n
	n <= 0 ifTrue: [
		Smalltalk garbageCollect.
		Object flushCache.
		^ 1 ].
	^ (self deepFlush: n - 1) + 1''.
cls compile: ''deepNlr: n block: blk
	| res |
	[ n <= 0
		ifTrue: [ blk value: 999 ]
		ifFalse: [ res := self deepNlr: n - 1 block: blk ] ]
	  ensure: [ ensures := ensures + 1 ].
	^ res''.
cls compile: ''runNlr: depth
	^ self deepNlr: depth block: [ :v | ^ v + depth ]''.
cls compile: ''deepCurtail: n block: blk
	| res |
	[ n <= 0
		ifTrue: [ res := blk value: 500 ]
		ifFalse: [ res := (self deepCurtail: n - 1 block: blk) + 1 ] ]
	  ifCurtailed: [ ensures := ensures + 1 ].
	^ res''.
cls compile: ''runCurtailNormal: depth
	^ self deepCurtail: depth block: [ :v | v ]''.
cls compile: ''runCurtailNlr: depth
	^ self deepCurtail: depth block: [ :v | ^ v + depth ]''.
cls compile: ''deepEx: n
	| v |
	[ n <= 0
		ifTrue: [ v := (Notification new messageText: ''''ping''''; signal) ]
		ifFalse: [ v := (self deepEx: n - 1) + 1 ] ]
	  ensure: [ ensures := ensures + 1 ].
	^ v''.
cls compile: ''marryDeep: n
	n <= 0 ifTrue: [ ^ thisContext sender sender selector ].
	^ self marryDeep: n - 1''.
cls compile: ''deepSignalAndSpin: n sem: sem
	[ n <= 0
		ifTrue: [ sem signal. [ true ] whileTrue: [ Processor yield ] ]
		ifFalse: [ ^ self deepSignalAndSpin: n - 1 sem: sem ] ]
	  ensure: [ ensures := ensures + 1 ]''.

inst := cls new init.
1 to: 200 do: [ :i |
	(inst deepFlush: 5) = 6 ifFalse: [ self error: ''warmup deepFlush'' ] ].

(inst deepFlush: 80) = 81 ifFalse: [ self error: ''deepFlush 80 failed'' ].

inst init.
1 to: 120 do: [ :i |
	nlrRes := inst runNlr: 25.
	nlrRes = 1024 ifFalse: [ self error: ''nlr mismatch: '' , nlrRes printString ] ].
inst ensures = (120 * 26) ifFalse: [ self error: ''nlr ensures mismatch: '' , inst ensures printString ].

inst init.
1 to: 150 do: [ :i |
	curtailRes := inst runCurtailNormal: 10.
	curtailRes = 510 ifFalse: [ self error: ''curtail normal mismatch: '' , curtailRes printString ] ].
inst ensures = 0 ifFalse: [ self error: ''ifCurtailed fired on normal return: '' , inst ensures printString ].
1 to: 40 do: [ :i |
	curtailRes := inst runCurtailNlr: 20.
	curtailRes = 520 ifFalse: [ self error: ''curtail nlr mismatch: '' , curtailRes printString ] ].
inst ensures = (40 * 21) ifFalse: [ self error: ''ifCurtailed ensures mismatch: '' , inst ensures printString ].

inst init.
1 to: 120 do: [ :i |
	exRes := [ inst deepEx: 25 ]
		on: Notification
		do: [ :ex |
			i even ifTrue: [ ex resume: 10 ] ifFalse: [ ex return: 777 ] ].
	(i even ifTrue: [ exRes = 35 ] ifFalse: [ exRes = 777 ])
		ifFalse: [ self error: ''ex mismatch at '' , i printString , '': '' , exRes printString ] ].
inst ensures = (120 * 26) ifFalse: [ self error: ''ex ensures mismatch: '' , inst ensures printString ].

1 to: 150 do: [ :i |
	(inst marryDeep: 30) = #marryDeep: ifFalse: [ self error: ''marryDeep mismatch'' ] ].

inst init.
termOk := false.
1 to: 20 do: [ :k |
	| s p |
	s := Semaphore new.
	p := [ inst deepSignalAndSpin: 15 sem: s ] forkAt: Processor activePriority - 1.
	s wait.
	p terminate ].
inst init.
[ | sem proc |
  sem := Semaphore new.
  proc := [
	  [ inst deepSignalAndSpin: 20 sem: sem ]
		  ensure: [ termOk := true ] ] forkAt: Processor activePriority - 1.
  sem wait.
  proc terminate ] value.
termOk ifFalse: [ self error: ''Process>>terminate ensure: did not run'' ].
inst ensures = 21 ifFalse: [ self error: ''Process>>terminate deep ensures='' , inst ensures printString ].'
]

{ #category : 'specs - cases' }
LLVMRuntimeStressSuite >> caseS4GcBecomeScavengeStormSpec [

	^ self
		  buildExactSpecNamed: 's4_gc_become_scavenge_storm'
		  passToken: 'PASS_S4_GC_BECOME_STORM'
		  body: '| cls arr1 arr2 total |
cls := (Object << #LLVMIRBecomeProbe slots: { #x. #y }; package: ''Unclassified'') install.
cls compile: ''x: a y: b x := a. y := b''.
cls compile: ''sum ^ x + y''.
cls compile: ''churn: list
	| acc |
	acc := 0.
	1 to: list size do: [ :i |
		| o tmp |
		o := list at: i.
		tmp := Array new: 16 withAll: i.
		acc := acc + o sum + (tmp at: 1) ].
	^ acc''.

arr1 := (1 to: 200) collect: [ :i | cls new x: i y: i * 2; yourself ].
arr2 := (1 to: 200) collect: [ :i | cls new x: i * 3 y: i * 4; yourself ].

1 to: 150 do: [ :r | total := cls new churn: arr1 ].
total = 80400 ifFalse: [ self error: ''pre-become total='' , total printString ].

1 to: 10 do: [ :r |
	arr1 elementsExchangeIdentityWith: arr2.
	r odd ifTrue: [ Smalltalk garbageCollect ] ifFalse: [ Smalltalk garbageCollectMost ].
	total := cls new churn: arr1.
	r odd
		ifTrue: [ total = 160800 ifFalse: [ self error: ''odd swap total='' , total printString ] ]
		ifFalse: [ total = 80400 ifFalse: [ self error: ''even swap total='' , total printString ] ] ].

(1 to: 100) do: [ :i |
	(arr1 at: i) becomeForward: (cls new x: 10 y: 20; yourself) ].
total := cls new churn: arr1.
total = 68250 ifFalse: [ self error: ''post-becomeForward total='' , total printString ].'
]

{ #category : 'specs - cases' }
LLVMRuntimeStressSuite >> caseS5FfiCallbackReentrantJitSpec [

	| prefix fullCode spec |
	prefix := self class sentinelPrefix , 'PASS_S5_FFI_CALLBACK_'.
	fullCode := String streamContents: [ :ws |
		ws
			nextPutAll: '| cls cbCalls buf cmpCb sentinelOut |
cls := (Object << #LLVMIRQSortProbe slots: #(); package: ''Unclassified'') install.
cls compile: ''qsort: base count: n size: sz compare: cb
	^ self ffiCall: #(void qsort(void *base, size_t n, size_t sz, FFICallback cb)) library: LibC''.
cls compile: ''cmpInt32: a with: b
	| va vb diff |
	va := a signedLongAt: 1.
	vb := b signedLongAt: 1.
	diff := [ va - vb ] on: Error do: [ :e | 0 ].
	^ diff < 0 ifTrue: [ -1 ] ifFalse: [ diff > 0 ifTrue: [ 1 ] ifFalse: [ 0 ] ]''.

cbCalls := 0.
cmpCb := FFICallback
	signature: #(int (void *a, void *b))
	block: [ :a :b |
		cbCalls := cbCalls + 1.
		(cbCalls \\ 150) = 0 ifTrue: [ Smalltalk garbageCollectMost ].
		cls new cmpInt32: a with: b ].

buf := ByteArray new: 200 * 4.
1 to: 200 do: [ :i |
	buf signedLongAt: (i - 1) * 4 + 1 put: ((201 - i) * 17 \\ 199) - 99 ].
cls new qsort: buf count: 200 size: 4 compare: cmpCb.

2 to: 200 do: [ :i |
	| prev cur |
	prev := buf signedLongAt: (i - 2) * 4 + 1.
	cur := buf signedLongAt: (i - 1) * 4 + 1.
	prev <= cur ifFalse: [ self error: ''qsort output not sorted at '' , i printString ] ].
cbCalls > 500 ifFalse: [ self error: ''too few callback calls: '' , cbCalls printString ].
sentinelOut := ''';
			nextPutAll: prefix;
			nextPutAll: ''' , cbCalls printString.
Stdio stdout nextPutAll: sentinelOut; lf; flush.
sentinelOut';
			lf ].
	spec := Dictionary new.
	spec at: 'name' put: 's5_ffi_callback_reentrant_jit'.
	spec at: 'sentinel' put: prefix.
	spec at: 'sentinelMode' put: #prefixPositiveInt.
	spec at: 'minIntValue' put: 501.
	spec at: 'env' put: self defaultCaseEnv.
	spec at: 'code' put: fullCode.
	^ spec
]

{ #category : 'specs - cases' }
LLVMRuntimeStressSuite >> caseS6SimdImmutabilityAndTailsSpec [

	^ self
		  buildExactSpecNamed: 's6_simd_immutability_and_tails'
		  passToken: 'PASS_S6_SIMD_IMMUTABILITY'
		  body: '| sizes immStr immBa caught |
sizes := #(0 1 2 7 8 15 16 17 31 32 33 63 64 65 127 128 129 257 1025).
sizes do: [ :n |
	| s1 s2 b1 b2 f1 f2 f3 dst |
	s1 := ByteString new: n withAll: $a.
	s2 := ByteString new: n withAll: $a.
	(s1 = s2) ifFalse: [ self error: ''eq fail n='' , n printString ].
	n > 0 ifTrue: [
		s2 at: n put: $b.
		(s1 < s2) ifFalse: [ self error: ''lt fail n='' , n printString ].
		(s2 indexOf: $b) = n ifFalse: [ self error: ''indexOf fail n='' , n printString ].
		(s2 findAnySubstring: #(''b'') startingAt: 1) = n ifFalse: [ self error: ''find fail n='' , n printString ] ].

	b1 := ByteArray new: n withAll: 42.
	b2 := ByteArray new: n withAll: 42.
	(b1 = b2) ifFalse: [ self error: ''ba eq fail n='' , n printString ].
	n > 0 ifTrue: [
		b2 at: n put: 43.
		(b1 = b2) ifTrue: [ self error: ''ba neq fail n='' , n printString ] ].

	n >= 5 ifTrue: [
		| src |
		dst := (1 to: n) collect: [ :i | i bitAnd: 255 ] as: ByteArray.
		dst replaceFrom: 3 to: n with: dst startingAt: 1.
		(dst at: 3) = 1 ifFalse: [ self error: ''overlap fwd fail n='' , n printString ].
		(dst at: n) = (n odd ifTrue: [ 1 ] ifFalse: [ 2 ])
			ifFalse: [ self error: ''overlap tail fail n='' , n printString ].
		src := (1 to: n) collect: [ :i | (i * 7) bitAnd: 255 ] as: ByteArray.
		dst := ByteArray new: n.
		dst replaceFrom: 1 to: n with: src startingAt: 1.
		(dst = src) ifFalse: [ self error: ''non-overlap copy fail n='' , n printString ] ].

	f1 := Float32Array new: n.
	f2 := Float32Array new: n.
	1 to: n do: [ :i | f1 at: i put: i asFloat. f2 at: i put: 2.0 ].
	f3 := f1 + f2.
	1 to: n do: [ :i |
		((f3 at: i) - (i asFloat + 2.0)) abs < 1.0e-4 ifFalse: [ self error: ''f32 add fail'' ] ].
	((f1 dot: f2) - (n * (n + 1)) asFloat) abs < 1.0e-1 ifFalse: [ self error: ''f32 dot fail'' ] ].

immStr := (ByteString new: 64 withAll: $x) beReadOnlyObject; yourself.
caught := false.
[ immStr at: 10 put: $y ] on: ModificationForbidden do: [ :e | caught := true ].
caught ifFalse: [ self error: ''immutable ByteString at:put: did not fail'' ].

caught := false.
[ immStr replaceFrom: 1 to: 64 with: (ByteString new: 64 withAll: $z) startingAt: 1 ]
	on: ModificationForbidden do: [ :e | caught := true ].
caught ifFalse: [ self error: ''immutable ByteString replaceFrom: did not fail'' ].

immBa := (ByteArray new: 64 withAll: 1) beReadOnlyObject; yourself.
caught := false.
[ immBa replaceFrom: 1 to: 64 with: (ByteArray new: 64 withAll: 2) startingAt: 1 ]
	on: ModificationForbidden do: [ :e | caught := true ].
caught ifFalse: [ self error: ''immutable ByteArray replaceFrom: did not fail'' ].'
]

{ #category : 'specs - cases' }
LLVMRuntimeStressSuite >> caseS7RsbSelfMutatingMethodInvalSpec [

	^ self
		  buildExactSpecNamed: 's7_rsb_self_mutating_method_inval'
		  passToken: 'PASS_S7_RSB_SELF_MUTATE'
		  body: '| cls inst m idx origByte newByte res1 res2 |
cls := (Object << #LLVMIRSelfMutProbe slots: #(); package: ''Unclassified'') install.
cls compile: ''mutateSelf: targetMethod at: bcIdx put: byteVal
	targetMethod at: bcIdx put: byteVal.
	^ true''.

inst := cls new.
m := cls >> #mutateSelf:at:put:.
idx := (m initialPC to: m size) detect: [ :pc | (m at: pc) = 89 ].
origByte := 89.
newByte := 90.

1 to: 250 do: [ :i |
	res1 := inst mutateSelf: m at: idx put: origByte.
	res1 == true ifFalse: [ self error: ''warmup mismatch: '' , res1 printString ] ].

res2 := inst mutateSelf: m at: idx put: newByte.
res2 == false ifFalse: [
	self error: ''RSB returned into stale JIT code! got='' , res2 printString , '' expected=false'' ].'
]

{ #category : 'specs - cases' }
LLVMRuntimeStressSuite >> caseS8BytesymbolPinAndMegaCacheSpec [

	^ self
		  buildExactSpecNamed: 's8_bytesymbol_pin_and_mega_cache'
		  passToken: 'PASS_S8_BYTESYMBOL_PIN_MEGA'
		  body: '| base subs objs sym1 r1 r2 r3 |
base := (Object << #LLVMIRSymPinBase slots: #(); package: ''Unclassified'') install.
subs := (1 to: 8) collect: [ :k |
	| c |
	c := (base << (#LLVMIRSymPinSub , k printString) asSymbol slots: #(); package: ''Unclassified'') install.
	c compile: ''megaPinSel ^ '' , k printString.
	c ].
base compile: ''sendDirectMega: list
	| acc |
	acc := 0.
	1 to: list size do: [ :i | acc := acc + (list at: i) megaPinSel ].
	^ acc''.

objs := subs collect: #new.
Smalltalk garbageCollect.

1 to: 300 do: [ :i | r1 := base new sendDirectMega: objs ].
r1 = 36 ifFalse: [ self error: ''pre-pin mega sum='' , r1 printString ].

sym1 := #megaPinSel.
sym1 pinInMemory.
sym1 isPinnedInMemory ifFalse: [ self error: ''pinInMemory failed'' ].

r2 := base new sendDirectMega: objs.
r2 = 36 ifFalse: [ self error: ''post-pin mega sum='' , r2 printString ].

6 to: 8 do: [ :k |
	(subs at: k) compile: ''megaPinSel ^ '' , (k + 100) printString ].
r3 := base new sendDirectMega: objs.
r3 = 336 ifFalse: [ self error: ''post-pin recompile mega sum='' , r3 printString ].'
]

{ #category : 'specs - cases' }
LLVMRuntimeStressSuite >> caseS9BulkBecomeMethodAndClassSpec [

	^ self
		  buildExactSpecNamed: 's9_bulk_become_method_and_class'
		  passToken: 'PASS_S9_BULK_BECOME'
		  body: '| c1 c2 m1 m2 inst r1 r2 r3 |
c1 := (Object << #LLVMIRBulkClsA slots: { #v }; package: ''Unclassified'') install.
c1 compile: ''v: x v := x''.
c1 compile: ''tag ^ v + 10''.
c2 := c1 shallowCopy.
c2 methodDict: c1 methodDict copy.
m1 := c1 >> #tag.
m2 := c1 compiler compile: ''tag ^ v + 200''.
c2 methodDict at: #tag put: m2.

inst := c1 new v: 5; yourself.
1 to: 200 do: [ :i | r1 := inst tag ].
r1 = 15 ifFalse: [ self error: ''pre-bulk r1='' , r1 printString ].

{ c1. m1 } elementsForwardIdentityTo: { c2. m2 } copyHash: true.
r2 := inst tag.
r2 = 205 ifFalse: [ self error: ''immediate post-bulk become r2='' , r2 printString ].
Smalltalk garbageCollect.
r3 := inst tag.
r3 = 205 ifFalse: [ self error: ''post-GC bulk become r3='' , r3 printString ].'
]

{ #category : 'specs - cases' }
LLVMRuntimeStressSuite >> caseS10ArenaFlushWithAotEntriesSpec [
	"The method cache entries of Pass 3 methods are compiled by Pass 2, then the code arena is
	 filled until it is flushed: no entry may keep the address of its code, which is overwritten."

	^ self
		  buildExactSpecNamed: 's10_arena_flush_with_aot_entries'
		  passToken: 'PASS_S10_ARENA_FLUSH_AOT'
		  body: '| cls object expected body answer |
cls := (Object << #LLVMIRFlushProbe slots: #(); package: ''Unclassified'') install.
cls compile: ''probe: i with: ordered with: dict with: set with: string
	<llvmJit: #never>
	| p r sum stream |
	p := Point x: i y: i + 1.
	r := Rectangle origin: p extent: 10 @ 20.
	sum := 0.
	ordered do: [ :e | sum := sum + e ].
	stream := WriteStream on: (String new: 4).
	stream nextPutAll: string; nextPut: $x.
	^ { (p + p) x. (p - 1) y. (p * 2) x. p negated y. p abs x. (p max: 7 @ 7) x. (p = p). p hash = p hash.
		r width. r height. r extent x. (r containsPoint: p). (r translateBy: 3) left. (r insetBy: 1) top.
		(r intersects: r). (r merge: r) right. (i max: 9). (i min: 9). (i between: 3 and: 90). (i gcd: 12).
		(dict at: 3). (dict at: i ifAbsent: [ #none ]). (dict includesKey: 5). (set includes: 4).
		ordered first. ordered last. (ordered at: 2). ordered size. sum. (ordered inject: 1 into: [ :a :b | a + b ]).
		(ordered collect: [ :e | e + i ]) last. (string beginsWith: ''''ab''''). (string endsWith: ''''yz''''). (string = ''''abxyz'''').
		(string indexOf: $x). stream contents. (1 to: i) size. (3 -> i) value }''.
cls compile: ''foo ^ self''.
"Each filler is one long method, so that few of them fill the code arena (16 MB)"
body := String streamContents: [ :s | 200 timesRepeat: [ s nextPutAll: '' foo'' ] ].
1 to: 500 do: [ :n |
	cls compile: ''fill'' , n printString , '' ^ self'' , body.
	cls compile: ''run'' , n printString , '' 1 to: 40 do: [ :i | self fill'' , n printString , '' ]'' ].
object := cls new.
answer := [ :i |
	(object
		 probe: i
		 with: (OrderedCollection with: 1 with: 2 with: 3)
		 with: (Dictionary newFrom: { (3 -> #three). (5 -> #five) })
		 with: (Set with: 4)
		 with: ''abxyz'') printString ].
expected := (1 to: 100) collect: answer.
1 to: 6 do: [ :round |
	1 to: 500 do: [ :n |
		| selector |
		selector := (''run'' , n printString) asSymbol.
		object perform: selector ].
	1 to: 100 do: [ :i |
		| found |
		found := answer value: i.
		found = (expected at: i) ifFalse: [
			self error: ''round '' , round printString , '' probe '' , i printString , '': '' , found ] ] ].'
]

{ #category : 'specs - cases' }
LLVMRuntimeStressSuite >> caseS11ObjectAsMethodSpec [
	"An object that is not a CompiledMethod in a method dictionary gets #run:with:in:. This one
	 looks like a method with a primitive to code that does not check the format of the object."

	^ self
		  buildExactSpecNamed: 's11_object_as_method'
		  passToken: 'PASS_S11_OBJECT_AS_METHOD'
		  body: '| proxyClass target driver proxy r |
proxyClass := (Object << #RvByteProxy layout: ByteLayout; package: ''Rv'') install.
proxyClass compile: ''run: aSelector with: args in: aReceiver ^ { #proxied. aSelector. args size }''.
target := (Object << #RvProxyTarget slots: {}; package: ''Rv'') install.
driver := (Object << #RvProxyDriver slots: {}; package: ''Rv'') install.
driver compile: ''drive: o | r | 1 to: 100 do: [ :i | r := o rvProxied ]. ^ r''.
proxy := proxyClass new: 32.
proxy at: 1 put: 1; at: 3 put: 8.
proxy at: 9 put: 248; at: 10 put: 111; at: 11 put: 0.
target addSelectorSilently: #rvProxied withMethod: proxy.
1 to: 60 do: [ :i | r := driver new drive: target new. r = #(proxied rvProxied 0) ifFalse: [ Stdio stdout << i printString << '' WRONG '' << r printString; lf; flush. Smalltalk exitFailure ] ].'
]

{ #category : 'specs - cases' }
LLVMRuntimeStressSuite >> caseS12AotRecursionLimitWithJitResumeSpec [
	"At the recursion limit of the AOT code an operation ends in the runtime, which leaves its result
	 in a register and an address in the JIT code of the method: the callers must continue there."

	^ self
		  buildExactSpecNamed: 's12_aot_recursion_limit_jit_resume'
		  passToken: 'PASS_S12_AOT_LIMIT_RESUME'
		  body: '| operators subs top driver nest big answer |
operators := #( #< #> #<= #>= ).
subs := (1 to: 4) collect: [ :i |
	(Point << (''LLVMIRSubPoint'' , i printString) asSymbol slots: #(); package: ''Unclassified'') install ].
top := (Point << #LLVMIRSuperPoint slots: #(); package: ''Unclassified'') install.
driver := (Object << #LLVMIRSubPointProbe slots: #(); package: ''Unclassified'') install.
operators doWithIndex: [ :op :i |
	top compile: ''super'' , i printString , '': p ^ super '' , op , '' p''.
	driver compile: ''do'' , i printString , '': a with: b ^ { 7. a '' , op , '' b. 9 }'' ].
driver := driver new.
top := top basicNew setX: 8 setY: 16; yourself.
"Points in Points: the AOT code calls itself for each level, down to a limit of 64. The classes
 alternate, so that no method cache entry reaches its tier-up count of 32 on the way."
nest := [ :depth :leaf :y |
	| p |
	p := leaf.
	1 to: depth do: [ :i | p := (subs at: i \\ 4 + 1) basicNew setX: p setY: y; yourself ].
	p ].
"A LargeInteger that the primitives of the VM accept"
big := 2 raisedTo: 62.
1 to: 3 do: [ :round |
	60 to: 72 do: [ :depth |
		operators doWithIndex: [ :op :i |
			| do a b |
			Object flushCache.
			do := (''do'' , i printString , '':with:'') asSymbol.
			a := nest value: depth value: big value: 1.
			b := nest value: depth value: big + 1 value: 2.
			"The method cache entries of the subclasses come first, with the AOT code of the method ..."
			60 timesRepeat: [ driver perform: do with: 8 with: 2 ].
			subs do: [ :each |
				| p |
				p := each basicNew setX: 8 setY: 16; yourself.
				driver perform: do with: p with: p ].
			"... then the method is compiled through the entry of its own class"
			60 timesRepeat: [ top perform: (''super'' , i printString , '':'') asSymbol with: top ].
			answer := driver perform: do with: a with: b.
			answer = { 7. i odd. 9 } ifFalse: [
				self error: ''depth '' , depth printString , '' '' , op , '' '' , answer printString ] ] ] ].'
]

{ #category : 'specs - cases' }
LLVMRuntimeStressSuite >> caseS13BitBltCountOfEmptyRectangleSpec [
	"Rule 32 answers the number of pixels that differ. The plugin did not reset the count for an
	 empty rectangle, and the 32-bit copies of the VM do not reach the plugin."

	^ self
		  buildExactSpecNamed: 's13_bitblt_count_of_empty_rectangle'
		  passToken: 'PASS_S13_BITBLT_EMPTY_COUNT'
		  body: '| black count copy |
black := (Form extent: 5 @ 1 depth: 1) fillBlack; yourself.
count := [ :width |
	(BitBlt toForm: black)
		fillColor: (Bitmap with: 0);
		destRect: (0 @ 0 extent: width @ 1);
		combinationRule: 32;
		copyBits ].
copy := [
	(BitBlt toForm: (Form extent: 9 @ 9 depth: 32))
		sourceForm: (Form extent: 9 @ 9 depth: 32);
		combinationRule: Form over;
		destRect: (0 @ 0 extent: 9 @ 9);
		copyBits ].
1 to: 100 do: [ :i |
	(count value: 5) = 5 ifFalse: [ self error: ''full '' , i printString ].
	i even ifTrue: [ copy value ].
	(count value: 0) = 0 ifFalse: [ self error: ''empty '' , i printString ].
	(count value: 3) = 3 ifFalse: [ self error: ''part '' , i printString ] ].'
]

{ #category : 'specs - cases' }
LLVMRuntimeStressSuite >> caseS14PlainBecomeSpec [
	"A become: of ordinary objects keeps the code of Pass 2. Everything that this code depends on and that
	 such a become: can change must be read again: see llvmir_jit_flush_plain_become."

	^ self
		  buildExactSpecNamed: 's14_plain_become'
		  passToken: 'PASS_S14_PLAIN_BECOME'
		  body: '| check base mid top object sub other association proxy proxyClass first second dictionary literal storm random model bad |
check := [ :name :found :wanted |
	found = wanted ifFalse: [ self error: name , '': '' , found printString , '' instead of '' , wanted printString ] ].
base := (Object << #LLVMIRPlainBase slots: { #a. #b }; sharedVariables: { #Shared }; package: ''Unclassified'') install.
base
	compile: ''a: anObject a := anObject'';
	compile: ''a ^ a'';
	compile: ''shared: anObject Shared := anObject'';
	compile: ''literal ^ #( 1 2 3 )'';
	compile: ''clean ^ [ :x | #( 7 8 ) at: x ]'';
	compile: ''sum: n | s | s := 0. 1 to: n do: [ :i | s := s + (self literal at: 1) + Shared + (a at: 1) + (self clean value: 1) ]. ^ s'';
	compile: ''swap: n with: x | s | s := 0. 1 to: n do: [ :i | i = (n // 2) ifTrue: [ self become: x ]. s := s + (a at: 1). b := i ]. ^ s'';
	compile: ''hash: aString | h | 1 to: 100 do: [ :i | h := ByteArray hashBytes: aString startingWith: i ]. ^ h''.
object := base new a: (Array with: 10); shared: 100; yourself.
check value: ''before'' value: (object sum: 20000) value: 20000 * 118.

"Objects that the code of the method reads: an instance variable, a literal, an association"
object a becomeForward: (Array with: 20).
check value: ''instance variable'' value: (object sum: 300) value: 300 * 128.
object literal beWritableObject; becomeForward: (Array with: 2 with: 2 with: 3).
check value: ''literal array'' value: (object sum: 300) value: 300 * 129.
association := base classVariableNamed: #Shared.
association becomeForward: (association copy write: 200; yourself).
check value: ''association'' value: (object sum: 300) value: 300 * 229.
base compile: ''late ^ [ :x | x + 1 ]''.
literal := (base >> #clean) literals detect: [ :each | each class name includesSubstring: ''Closure'' ] ifNone: [ nil ].
literal ifNotNil: [
	literal beWritableObject.
	literal becomeForward: ((base >> #late) literals detect: [ :each | each class name includesSubstring: ''Closure'' ]).
	check value: ''clean closure'' value: (object sum: 300) value: 300 * 224 ].

"The receiver of an active method"
object := base new a: #( 1 ); yourself.
object swap: 4000 with: (base new a: #( 1 ); yourself).
check
	value: ''receiver''
	value: ((base new a: #( 1 ); yourself) swap: 2000 with: (base new a: #( 1000 ); yourself))
	value: 999 + (1001 * 1000).

"The target of a super send depends on the methodClass association of the method and on the
 superclass of that class, and neither is a class in the class table, a method or a symbol"
base compile: ''tag ^ 1 + a size''; compile: ''tag: x ^ x + 10''.
other := (base << #LLVMIRPlainOther slots: {}; package: ''Unclassified'') install.
other compile: ''tag ^ 2 + a size''; compile: ''tag: x ^ x + 20''.
mid := (base << #LLVMIRPlainMid slots: {}; package: ''Unclassified'') install.
mid compile: ''tag ^ super tag * 100''; compile: ''tag: x ^ (super tag: x) * 100''.
top := (mid << #LLVMIRPlainTop slots: {}; package: ''Unclassified'') install.
top compile: ''run: n | r | 1 to: n do: [ :i | r := self tag + (self tag: i) - (i * 100) ]. ^ r''.
object := top new a: #(); yourself.
check value: ''super before'' value: (object run: 5000) value: 1100.
sub := (other << #LLVMIRPlainSub slots: {}; package: ''Unclassified'') install.
{ mid >> #tag. mid >> #tag: } do: [ :method |
	(method literalAt: method numLiterals) becomeForward: #LLVMIRPlainSub -> sub ].
check value: ''super with another association'' value: (object run: 300) value: 2200.

"A copy of a class is not in the class table, so its become: is one of an ordinary object"
first := mid shallowCopy.
second := mid shallowCopy.
first instVarNamed: ''superclass'' put: other.
base compile: ''copied ^ 5''.
other compile: ''copied ^ 6''.
mid compile: ''copied ^ super copied''.
top compile: ''copied: n | r | 1 to: n do: [ :i | r := self copied ]. ^ r''.
(mid >> #copied) literalAt: (mid >> #copied) numLiterals put: #none -> first.
check value: ''super with a copied class'' value: (object copied: 5000) value: 6.
first becomeForward: second.
check value: ''super with another copied class'' value: (object copied: 300) value: 5.

"An object in the place of a method, and a method dictionary"
proxyClass := (Object << #LLVMIRPlainProxy slots: { #value }; package: ''Unclassified'') install.
proxyClass
	compile: ''value: anObject value := anObject'';
	compile: ''run: aSelector with: arguments in: aReceiver ^ value'';
	compile: ''methodClass: aClass'';
	compile: ''selector: aSymbol'';
	compile: ''pragmas ^ #()''.
proxy := proxyClass new value: 1; yourself.
top methodDict at: #proxied put: proxy.
top compile: ''proxies: n | r | 1 to: n do: [ :i | r := self proxied ]. ^ r''.
Object flushCache.
check value: ''object as method'' value: (object proxies: 5000) value: 1.
proxy becomeForward: (proxyClass new value: 2; yourself).
check value: ''another object as method'' value: (object proxies: 300) value: 2.
top methodDict removeKey: #proxied.
dictionary := top methodDict.
dictionary becomeForward: dictionary copy.
check value: ''method dictionary'' value: (object copied: 300) value: 5.
top compile: ''copied ^ 7''.
check value: ''method in the new dictionary'' value: (object copied: 300) value: 7.

"The special objects, and many objects that change places in hot code"
Smalltalk recreateSpecialObjectsArray.
check value: ''special objects'' value: (object copied: 300) value: 7.
random := 42.
storm := (1 to: 64) collect: [ :i | base new a: { i }; yourself ].
model := (1 to: 64) asArray.
bad := 0.
1 to: 20000 do: [ :i |
	| x y |
	random := random * 1103515245 + 12345 bitAnd: 16r7FFFFFFF.
	x := (random >> 8) \\ 64 + 1.
	y := (random >> 16) \\ 64 + 1.
	x = y ifFalse: [
		(storm at: x) become: (storm at: y).
		model swap: x with: y ].
	((storm at: x) a at: 1) = (model at: x) ifFalse: [ bad := bad + 1 ].
	i \\ 3 = 0 ifTrue: [ (storm at: x) a becomeForward: { model at: x } ].
	(storm at: y) a first = (model at: y) ifFalse: [ bad := bad + 1 ] ].
check value: ''storm'' value: bad value: 0.'
]

{ #category : 'specs - cases' }
LLVMRuntimeStressSuite >> caseS15PerformAndAccessorsSpec [
	"The stubs of Pass 2 for perform: with 0 to 3 arguments and for the accessors of any instance variable
	 answer what the interpreter answers, also when perform: must refuse or hand over."

	^ self
		  buildExactSpecNamed: 's15_perform_and_accessors'
		  passToken: 'PASS_S15_PERFORM_ACCESSORS'
		  body: '| check wide object other loop proxyClass proxy fails calls |
check := [ :name :found :wanted |
	found = wanted ifFalse: [ self error: name , '': '' , found printString , '' instead of '' , wanted printString ] ].
fails := [ :block | [ block value. nil ] on: Error do: [ :error | error return: error class name ] ].

"Accessors of the instance variables 1 to 300"
wide := (Object
	<< #LLVMIRWide
	slots: ((1 to: 300) collect: [ :i | (''v'' , i printString) asSymbol ]);
	package: ''Unclassified'') install.
#( 1 31 32 33 34 47 48 100 255 256 257 ) do: [ :i |
	wide compile: ''v'' , i printString , '' ^ v'' , i printString ].
wide
	compile: ''answer: n | r | 1 to: n do: [ :i | r := { self v1. self v31. self v32. self v33. self v34. self v47. self v48. self v100. self v255. self v256. self v257 } ]. ^ r'';
	compile: ''all: anObject n: n | r | 1 to: n do: [ :i | r := anObject v33 ]. ^ r''.
object := wide new.
1 to: 300 do: [ :i | object instVarAt: i put: i ].
check value: ''instance variables'' value: (object answer: 2000) value: #( 1 31 32 33 34 47 48 100 255 256 257 ).
object instVarAt: 33 put: #new; instVarAt: 257 put: nil.
check value: ''changed'' value: (object answer: 2) value: { 1. 31. 32. #new. 34. 47. 48. 100. 255. 256. nil }.
other := (1 to: 12) collect: [ :i |
	| class instance |
	class := (wide << (''LLVMIRWide'' , i printString) asSymbol slots: {}; package: ''Unclassified'') install.
	instance := class new.
	instance instVarAt: 33 put: i negated.
	instance ].
1 to: 300 do: [ :round |
	other doWithIndex: [ :each :i |
		check value: ''megamorphic'' value: (object all: each n: 3) value: i negated ] ].
wide compile: ''v33 ^ v34''.
check value: ''other accessor'' value: (object all: object n: 100) value: 34.
check value: ''other accessor, megamorphic'' value: (object all: other first n: 100) value: nil.
wide compile: ''v33 ^ v33 , v32 printString''.
object instVarAt: 33 put: ''x''.
check value: ''no accessor'' value: (object all: object n: 100) value: ''x32''.

"perform: with 0 to 3 arguments, of methods that nothing else sends"
wide
	compile: ''p0 ^ { self }'';
	compile: ''p1: a | t | ^ { self. a. t }'';
	compile: ''p2: a with: b | t u | ^ { self. a. b. t. u }'';
	compile: ''p3: a with: b with: c | t u v | ^ { self. a. b. c. t. u. v }'';
	compile: ''p4: a with: b with: c with: d ^ { a. b. c. d }'';
	compile: ''do: s0 with: s1 with: s2 with: s3 on: x n: n | r | 1 to: n do: [ :i |
		r := { x perform: s0. x perform: s1 with: 1. x perform: s2 with: 1 with: i. x perform: s3 with: i with: 2 with: 3. i } ]. ^ r''.
loop := [ :receiver :n | object do: #p0 with: #p1: with: #p2:with: with: #p3:with:with: on: receiver n: n ].
calls := [ :receiver :n | {
	{ receiver }.
	{ receiver. 1. nil }.
	{ receiver. 1. n. nil. nil }.
	{ receiver. n. 2. 3. nil. nil. nil }.
	n } ].
check value: ''perform'' value: (loop value: object value: 3000) value: (calls value: object value: 3000).
1 to: 200 do: [ :round |
	other do: [ :each |
		check value: ''perform, megamorphic'' value: (loop value: each value: 3) value: (calls value: each value: 3) ] ].
Smalltalk garbageCollect.
check value: ''perform after a GC'' value: (loop value: object value: 50) value: (calls value: object value: 50).
Object flushCache.
check value: ''perform after a flush'' value: (loop value: object value: 50) value: (calls value: object value: 50).
wide compile: ''p2: a with: b ^ b -> a''.
check value: ''recompiled'' value: ((loop value: object value: 300) at: 3) value: 300 -> 1.
wide compile: ''deep: n with: a with: b n = 0 ifTrue: [ ^ a -> b ]. ^ self perform: #deep:with:with: with: n - 1 with: b with: a''.
check value: ''recursion'' value: (object deep: 20001 with: #a with: #b) value: #b -> #a.

"Primitives, blocks and immediate receivers as targets"
wide compile: ''on: x s: selector a: a b: b n: n | r | 1 to: n do: [ :i | r := x perform: selector with: a with: b ]. ^ r''.
{
	{ #( 1 2 3 ) copy. #at:put:. 2. 9. 9 }.
	{ [ :a :b | a - b ]. #value:value:. 7. 3. 4 }.
	{ 5. #between:and:. 1. 9. true }.
	{ ''hello'' copy. #copyFrom:to:. 2. 3. ''el'' }.
	{ 2.5. #between:and:. 3. 9. false }.
	{ #( 1 2 3 ). #with:collect:. #( 1 1 1 ). [ :a :b | a + b ]. #( 2 3 4 ) } } do: [ :case |
	#( 1 100 2000 ) do: [ :n |
		check
			value: case second
			value: (object on: case first s: case second a: case third b: case fourth n: n)
			value: case fifth ] ].

"What perform: must refuse or hand over"
1 to: 200 do: [ :i |
	check value: ''too few'' value: (fails value: [ object on: object s: #p1: a: 1 b: 2 n: 1 ]) notNil value: true.
	check value: ''too many'' value: (fails value: [ object on: object s: #p3:with:with: a: 1 b: 2 n: 1 ]) notNil value: true.
	check
		value: ''not understood''
		value: (fails value: [ object on: object s: #llvmirNone:none: a: 1 b: 2 n: 1 ])
		value: #MessageNotUnderstood ].
check value: ''after errors'' value: (object on: object s: #p2:with: a: 1 b: 2 n: 100) value: 2 -> 1.
proxyClass := (Object << #LLVMIRPerformProxy slots: {}; package: ''Unclassified'') install.
proxyClass
	compile: ''run: aSelector with: arguments in: aReceiver ^ { aSelector }, arguments'';
	compile: ''methodClass: aClass'';
	compile: ''selector: aSymbol'';
	compile: ''pragmas ^ #()''.
proxy := proxyClass new.
wide methodDict at: #obj:as: put: proxy.
Object flushCache.
check value: ''object as method'' value: (object on: object s: #obj:as: a: 1 b: 2 n: 500) value: #( #obj:as: 1 2 ).
wide methodDict removeKey: #obj:as:.

"The clock"
wide compile: ''clock: n | last now | last := 0. 1 to: n do: [ :i | now := Time primUTCMicrosecondsClock. now < last ifTrue: [ ^ false ]. last := now ]. ^ last > 0''.
check value: ''clock'' value: (object clock: 20000) value: true.'
]

{ #category : 'specs - cases' }
LLVMRuntimeStressSuite >> caseS16BitBltRulesMatchPluginSpec [
	"The VM does some copyBits by itself. Rules 0, 3, 15 and 34 must give what the plugin gives. Rule 15 leaves
	 the destination as it is, and the VM used to fill it with ones."

	^ self
		  buildExactSpecNamed: 's16_bitblt_rules_match_plugin'
		  passToken: 'PASS_S16_BITBLT_RULES'
		  body: '| names next random form copies blitClass outcomes rule transparent |
"The same BitBlt twice: the VM does it by itself when destX is a SmallInteger, and gives it to the
 plugin when destX is a Float"
blitClass := (BitBlt << #LLVMIRBitBlt slots: {}; package: ''Unclassified'') install.
blitClass compile: ''blit <primitive: ''''primitiveCopyBits'''' module: ''''BitBltPlugin''''> ^ #failed''.
names := #( ''destX'' ''destY'' ''width'' ''height'' ''sourceX'' ''sourceY'' ''clipX'' ''clipY'' ''clipWidth'' ''clipHeight'' ).
next := 4242.
random := [ :limit |
	next := next * 1103515245 + 12345 bitAnd: 16r7FFFFFFF.
	(next >> 8) \\ limit + 1 ].
form := [ :width :height |
	| new |
	new := Form extent: width @ height depth: 32.
	1 to: new bits size do: [ :i |
		new bits at: i put: ((#( 0 255 1 128 ) at: (random value: 4)) bitShift: 24) + (random value: 16777216) - 1 ].
	new ].
1 to: 15000 do: [ :i |
	| target source same halftone numbers |
	rule := #( 0 3 15 34 3 34 ) at: (random value: 6).
	target := form value: (random value: 40) value: (random value: 12).
	source := form value: (random value: 40) value: (random value: 12).
	same := (random value: 3) = 1.
	transparent := (random value: 4) = 1.
	halftone := (random value: 4) = 1 ifTrue: [
		            (Bitmap new: (random value: 3)) atAllPut: (random value: 1000000); yourself ].
	numbers := #( #( 50 10 ) #( 20 5 ) #( 50 3 ) #( 16 2 ) #( 30 10 ) #( 15 5 ) #( 20 10 ) #( 10 5 ) #( 50 3 ) #( 16 2 ) )
		           collect: [ :range | (random value: range first) - range last ].
	(rule = 34 and: [ transparent ]) ifFalse: [
		copies := { target. Form extent: target extent depth: 32 bits: target bits copy }.
		outcomes := copies collect: [ :each |
			            | blit |
			            blit := blitClass toForm: each.
			            transparent ifFalse: [ blit sourceForm: (same ifTrue: [ each ] ifFalse: [ source ]) ].
			            blit combinationRule: rule.
			            blit instVarNamed: ''halftoneForm'' put: halftone.
			            names with: numbers do: [ :name :number | blit instVarNamed: name put: number ].
			            each == copies last ifTrue: [ blit instVarNamed: ''destX'' put: numbers first asFloat ].
			            blit blit == #failed ].
		(outcomes first = outcomes last and: [ copies first bits = copies last bits ]) ifFalse: [
			self error: ''rule '' , rule printString , '' '' , numbers printString ] ] ].'
]

{ #category : 'accessing' }
LLVMRuntimeStressSuite >> caseSpecNamed: aString [

	^ self caseSpecs
		  detect: [ :spec | (spec at: 'name') = aString ]
		  ifNone: [ self error: 'Unknown stress case: ' , aString asString ]
]

{ #category : 'accessing' }
LLVMRuntimeStressSuite >> caseSpecs [

	^ Array streamContents: [ :s |
		  s
			  nextPut: self caseS1ForkMemfdAtforkIsolationSpec;
			  nextPut: self caseS2MegaPicSuperInvalidationSpec;
			  nextPut: self caseS3RetmapUnwindExceptionsNlrTerminateSpec;
			  nextPut: self caseS4GcBecomeScavengeStormSpec;
			  nextPut: self caseS5FfiCallbackReentrantJitSpec;
			  nextPut: self caseS6SimdImmutabilityAndTailsSpec;
			  nextPut: self caseS7RsbSelfMutatingMethodInvalSpec;
			  nextPut: self caseS8BytesymbolPinAndMegaCacheSpec;
			  nextPut: self caseS9BulkBecomeMethodAndClassSpec;
			  nextPut: self caseS10ArenaFlushWithAotEntriesSpec;
			  nextPut: self caseS11ObjectAsMethodSpec;
			  nextPut: self caseS12AotRecursionLimitWithJitResumeSpec;
			  nextPut: self caseS13BitBltCountOfEmptyRectangleSpec;
			  nextPut: self caseS14PlainBecomeSpec;
			  nextPut: self caseS15PerformAndAccessorsSpec;
			  nextPut: self caseS16BitBltRulesMatchPluginSpec ]
]

{ #category : 'private - specs' }
LLVMRuntimeStressSuite >> defaultCaseEnv [

	| env |
	env := Dictionary new.
	env at: 'LLVMIR_JIT_STATS' put: '1'.
	^ env
]

{ #category : 'emitting' }
LLVMRuntimeStressSuite >> emitCasesMatching: filterCollection intoDirectory: dirPathString [

	| dir selected |
	dir := dirPathString asFileReference.
	dir ensureCreateDirectory.
	selected := self selectCasesMatching: filterCollection.
	selected isEmpty ifTrue: [
		self error: 'No runtime stress cases matched filter: ' , filterCollection asArray printString ].
	(dir / 'manifest.tsv') ensureDelete; writeStreamDo: [ :manifest |
		selected doWithIndex: [ :spec :idx |
			| name stName envName envDict |
			name := spec at: 'name'.
			stName := name , '.st'.
			envName := name , '.env'.
			envDict := spec at: 'env'.
			self validateEnvDictionary: envDict.
			(dir / stName) ensureDelete; writeStreamDo: [ :ws |
				ws nextPutAll: (spec at: 'code') ].
			(dir / envName) ensureDelete; writeStreamDo: [ :ws |
				envDict keys sorted do: [ :k |
					ws
						nextPutAll: k;
						nextPut: $=;
						nextPutAll: (envDict at: k);
						lf ] ].
			manifest
				nextPutAll: idx printString;
				tab;
				nextPutAll: name;
				tab;
				nextPutAll: stName;
				tab;
				nextPutAll: envName;
				tab;
				nextPutAll: (spec at: 'sentinel');
				lf ] ].
	^ selected
]

{ #category : 'private - parsing' }
LLVMRuntimeStressSuite >> extractJitStatsLineFromStderr: stderrString [

	| hit |
	hit := ''.
	stderrString ifNil: [ ^ hit ].
	stderrString linesDo: [ :line |
		| trimmed lower |
		trimmed := line trimBoth.
		lower := trimmed asLowercase.
		((trimmed includesSubstring: 'compiled=') or: [ lower includesSubstring: 'jit' ])
			ifTrue: [ hit := trimmed ] ].
	^ hit
]

{ #category : 'private - parsing' }
LLVMRuntimeStressSuite >> lineMatchesSpec: specDict line: rawLine [

	| line mode sentinel suffix val minVal |
	line := self stripSingleQuotes: rawLine trimBoth.
	line isEmpty ifTrue: [ ^ false ].
	mode := specDict at: 'sentinelMode' ifAbsent: [ #exact ].
	sentinel := specDict at: 'sentinel'.
	mode = #exact ifTrue: [ ^ line = sentinel ].
	mode = #prefixPositiveInt ifTrue: [
		(line beginsWith: sentinel) ifFalse: [ ^ false ].
		suffix := line copyFrom: sentinel size + 1 to: line size.
		suffix isEmpty ifTrue: [ ^ false ].
		(suffix allSatisfy: [ :ch | ch between: $0 and: $9 ]) ifFalse: [ ^ false ].
		val := suffix asInteger.
		minVal := specDict at: 'minIntValue' ifAbsent: [ 1 ].
		^ val >= minVal ].
	self error: 'Unsupported sentinelMode: ' , mode asString
]

{ #category : 'private - formatting' }
LLVMRuntimeStressSuite >> padRight: aString to: widthInteger [

	aString size >= widthInteger ifTrue: [ ^ aString ].
	^ aString , (String new: widthInteger - aString size withAll: Character space)
]

{ #category : 'filtering' }
LLVMRuntimeStressSuite >> selectCasesMatching: filterCollection [

	| cleanFilters |
	filterCollection ifNil: [ ^ self caseSpecs ].
	cleanFilters := (filterCollection collect: [ :f | f asString trimBoth ])
		                reject: [ :f | f isEmpty ].
	cleanFilters isEmpty ifTrue: [ ^ self caseSpecs ].
	^ self caseSpecs select: [ :spec |
		  | name |
		  name := spec at: 'name'.
		  cleanFilters anySatisfy: [ :sub | name includesSubstring: sub ] ]
]

{ #category : 'private - parsing' }
LLVMRuntimeStressSuite >> stripSingleQuotes: aString [

	| s |
	s := aString.
	(s size >= 2 and: [ s first = $' and: [ s last = $' ] ])
		ifTrue: [ ^ s copyFrom: 2 to: s size - 1 ].
	^ s
]

{ #category : 'validation' }
LLVMRuntimeStressSuite >> validateCaseNamed: nameString exitCode: exitCodeInteger stdout: stdoutString stderr: stderrString [

	^ self
		  validateCaseSpec: (self caseSpecNamed: nameString)
		  exitCode: exitCodeInteger
		  stdout: stdoutString
		  stderr: stderrString
]

{ #category : 'validation' }
LLVMRuntimeStressSuite >> validateCaseSpec: specDict exitCode: exitCodeInteger stdout: stdoutString stderr: stderrString [

	| matchedLine jitLine ok reason res |
	matchedLine := ''.
	(stdoutString ifNil: [ '' ]) linesDo: [ :ln |
		(self lineMatchesSpec: specDict line: ln) ifTrue: [
			matchedLine := self stripSingleQuotes: ln trimBoth ] ].
	jitLine := self extractJitStatsLineFromStderr: stderrString.
	ok := exitCodeInteger = 0 and: [ matchedLine isNotEmpty ].
	reason := nil.
	ok ifFalse: [
		exitCodeInteger ~= 0
			ifTrue: [ reason := 'non-zero exit code ' , exitCodeInteger printString ]
			ifFalse: [
				reason := 'missing valid STRESS_OK sentinel matching ' , (specDict at: 'sentinel') ] ].
	res := Dictionary new.
	res at: 'name' put: (specDict at: 'name').
	res at: 'ok' put: ok.
	res at: 'exitCode' put: exitCodeInteger.
	res at: 'matchedSentinel' put: matchedLine.
	res at: 'jitStatsLine' put: jitLine.
	res at: 'reason' put: reason.
	^ res
]

{ #category : 'validation' }
LLVMRuntimeStressSuite >> validateEnvDictionary: envDict [

	envDict isDictionary ifFalse: [
		self error: 'Case env must be a Dictionary' ].
	envDict keysAndValuesDo: [ :k :v |
		(k isString and: [ k isNotEmpty ]) ifFalse: [
			self error: 'Invalid empty env variable key' ].
		((k beginsWith: 'LLVMIR_JIT_') or: [ k beginsWith: 'LLVMIR_AOT_' ]) ifFalse: [
			self error: 'Unexpected stress env key outside LLVMIR_JIT_*/LLVMIR_AOT_*: ' , k ].
		(k allSatisfy: [ :ch |
			 (ch between: $A and: $Z) or: [ (ch between: $0 and: $9) or: [ ch = $_ ] ] ])
			ifFalse: [ self error: 'Malformed env variable key: ' , k ].
		v isString ifFalse: [
			self error: 'Env value for ' , k , ' must be a String' ] ].
	^ true
]

{ #category : 'verification' }
LLVMRuntimeStressSuite >> verifyRunDirectory: runDirPath vmPath: vmPathString imagePath: imagePathString [

	| dir manifestFile lines failures total summaryLines |
	dir := runDirPath asFileReference.
	manifestFile := dir / 'manifest.tsv'.
	manifestFile exists ifFalse: [
		self error: 'Missing stress manifest.tsv in ' , dir pathString ].
	lines := manifestFile contents lines reject: [ :ln | ln trimBoth isEmpty ].
	lines isEmpty ifTrue: [
		self error: 'Empty stress manifest.tsv in ' , dir pathString ].
	failures := 0.
	total := lines size.
	summaryLines := OrderedCollection new.
	summaryLines add: 'stress_runtime: vm=' , vmPathString.
	summaryLines add: 'stress_runtime: image=' , imagePathString.
	summaryLines add: (String new: 88 withAll: $-).
	lines do: [ :row |
		| fields name rc outText errText elapsedStr check statusStr tailLine |
		fields := row splitOn: Character tab.
		name := fields second.
		rc := ((dir / (name , '.rc')) contents trimBoth) asInteger.
		elapsedStr := (dir / (name , '.time')) exists
			              ifTrue: [ (dir / (name , '.time')) contents trimBoth ]
			              ifFalse: [ '0.00' ].
		outText := (dir / (name , '.out')) exists
			           ifTrue: [ (dir / (name , '.out')) contents ]
			           ifFalse: [ '' ].
		errText := (dir / (name , '.err')) exists
			           ifTrue: [ (dir / (name , '.err')) contents ]
			           ifFalse: [ '' ].
		check := self
			         validateCaseNamed: name
			         exitCode: rc
			         stdout: outText
			         stderr: errText.
		statusStr := (check at: 'ok')
			             ifTrue: [ 'PASS' ]
			             ifFalse: [ 'FAIL(rc=' , rc printString , ')' ].
		tailLine := (check at: 'matchedSentinel') isNotEmpty
			            ifTrue: [ check at: 'matchedSentinel' ]
			            ifFalse: [
				            | outLines |
				            outLines := outText trimBoth lines.
				            outLines isEmpty
					            ifTrue: [ '' ]
					            ifFalse: [ outLines last ] ].
		summaryLines add:
			'  ' , (self padRight: name to: 42) , ' '
			, (self padRight: statusStr to: 12) , ' (' , elapsedStr , 's)  ' , tailLine.
		(check at: 'jitStatsLine') isNotEmpty ifTrue: [
			summaryLines add: '     stats: ' , (check at: 'jitStatsLine') ].
		(check at: 'ok') ifFalse: [
			failures := failures + 1.
			summaryLines add: '     REASON: ' , ((check at: 'reason') ifNil: [ 'failed' ]).
			summaryLines add: '     STDOUT: ' , (outText copyFrom: 1 to: (600 min: outText size)).
			summaryLines add: '     STDERR: ' , (errText copyFrom: 1 to: (1200 min: errText size)) ] ].
	summaryLines add: (String new: 88 withAll: $-).
	summaryLines add:
		'stress_runtime: ' , (total - failures) printString , '/' , total printString , ' PASSED'.
	^ Dictionary new
		  at: 'allPassed' put: failures = 0;
		  at: 'total' put: total;
		  at: 'passed' put: total - failures;
		  at: 'failures' put: failures;
		  at: 'reportText' put: (String lf join: summaryLines);
		  yourself
]
