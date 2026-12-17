"
Shared Pass 2 Copy-and-Patch relocation hole declarations and IR emission
helpers (`emit_imm32`, `emit_imm64_signed`, `emit_imm64_nonneg`, `emit_cur_ip`,
`emit_indirect_tail_thunk`, `emit_fallthrough`, `emit_jump_target`,
`emit_rsb_call`, `emit_send_pic`) for x86_64 and aarch64 stencils.
"
Class {
	#name : 'LLVMPass2HoleHelpers',
	#superclass : 'Object',
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'constants' }
LLVMPass2HoleHelpers class >> a64RsbCallConstraints [

	^ '={x22},={x23},={x24},={x25},={x16},={x21},{x16},{x20},{x21},{x22},{x23},{x24},{x25},~{x0},~{x1},~{x2},~{x3},~{x4},~{x5},~{x6},~{x7},~{x8},~{x9},~{x10},~{x11},~{x12},~{x13},~{x14},~{x15},~{x17},~{x19},~{x26},~{x27},~{x28},~{q0},~{q1},~{q2},~{q3},~{q4},~{q5},~{q6},~{q7},~{q8},~{q9},~{q10},~{q11},~{q12},~{q13},~{q14},~{q15},~{q16},~{q17},~{q18},~{q19},~{q20},~{q21},~{q22},~{q23},~{q24},~{q25},~{q26},~{q27},~{q28},~{q29},~{q30},~{q31},~{nzcv},~{memory}'
]

{ #category : 'emitting' }
LLVMPass2HoleHelpers class >> emitCurIpInto: bLines tg: tg target: target holeName: holeName [

	| mp off64 res |
	mp := tg next: 'mip'.
	off64 := self emitImm64NonnegInto: bLines tg: tg target: target name: holeName.
	res := tg next: 'cip'.
	bLines add: '  ' , mp , ' = inttoptr i64 %method to ptr'.
	bLines add: '  ' , res , ' = getelementptr inbounds i8, ptr ' , mp , ', i64 ' , off64.
	^ res
]

{ #category : 'emitting' }
LLVMPass2HoleHelpers class >> emitCurIpInto: bLines tg: tg target: target [

	^ self
		  emitCurIpInto: bLines
		  tg: tg
		  target: target
		  holeName: 'cur_ip_off'
]

{ #category : 'emitting' }
LLVMPass2HoleHelpers class >> emitFallthroughInto: bLines tg: tg cc: ccStr sp: spVar tos: tosVar hasTos: hasTos [

	| r tosArg |
	r := tg next: 'ft'.
	tosArg := hasTos
		          ifTrue: [ tosVar ]
		          ifFalse: [ 'poison' ].
	bLines add:
		'  ' , r , ' = musttail call ' , ccStr
		, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr %ip, ptr ' , spVar
		, ', ptr %fp, i64 ' , tosArg , ', i64 %method)'.
	bLines add: '  ret i64 ' , r
]

{ #category : 'emitting' }
LLVMPass2HoleHelpers class >> emitImm32Into: bLines tg: tg target: target name: name dst: dstOrNil [

	| res |
	res := dstOrNil ifNil: [ tg next: 'imm' ].
	target = 'x86_64'
		ifTrue: [ bLines add: '  ' , res , ' = ptrtoint ptr @__vm_imm_' , name , ' to i32' ]
		ifFalse: [ bLines add: '  ' , res , ' = load i32, ptr @__vm_hole_' , name , ', align 4' ].
	^ res
]

{ #category : 'emitting' }
LLVMPass2HoleHelpers class >> emitImm32Into: bLines tg: tg target: target name: name [

	^ self
		  emitImm32Into: bLines
		  tg: tg
		  target: target
		  name: name
		  dst: nil
]

{ #category : 'emitting' }
LLVMPass2HoleHelpers class >> emitImm64NonnegInto: bLines tg: tg target: target name: name [

	| v32 v64 |
	target = 'x86_64' ifTrue: [
		v64 := tg next: 'u64'.
		bLines add: '  ' , v64 , ' = ptrtoint ptr @__vm_imm_' , name , ' to i64'.
		^ v64 ].
	v32 := tg next: 'u32'.
	v64 := tg next: 'u64'.
	bLines add: '  ' , v32 , ' = load i32, ptr @__vm_hole_' , name , ', align 4'.
	bLines add: '  ' , v64 , ' = zext i32 ' , v32 , ' to i64'.
	^ v64
]

{ #category : 'emitting' }
LLVMPass2HoleHelpers class >> emitImm64SignedInto: bLines tg: tg target: target name: name [

	| v32 v64 |
	target = 'x86_64' ifTrue: [
		v64 := tg next: 's64'.
		bLines add: '  ' , v64 , ' = ptrtoint ptr @__vm_imm_' , name , ' to i64'.
		^ v64 ].
	v32 := tg next: 's32'.
	v64 := tg next: 's64'.
	bLines add: '  ' , v32 , ' = load i32, ptr @__vm_hole_' , name , ', align 4'.
	bLines add: '  ' , v64 , ' = sext i32 ' , v32 , ' to i64'.
	^ v64
]

{ #category : 'emitting' }
LLVMPass2HoleHelpers class >> emitIndirectTailThunkInto: bLines tg: tg cc: ccStr thunkHole: thunkHole ip: ipVar sp: spVar fp: fpVar tos: tosVar method: mVar [

	| fn res |
	fn := tg next: 'thfn'.
	res := tg next: 'thr'.
	bLines add: '  ' , fn , ' = load ptr, ptr ' , thunkHole , ', align 8'.
	bLines add:
		'  ' , res , ' = musttail call ' , ccStr , 'i64 ' , fn
		, '(ptr %vm, ptr ' , ipVar , ', ptr ' , spVar , ', ptr ' , fpVar
		, ', i64 ' , tosVar , ', i64 ' , mVar , ')'.
	bLines add: '  ret i64 ' , res
]

{ #category : 'emitting' }
LLVMPass2HoleHelpers class >> emitJumpTargetInto: bLines tg: tg cc: ccStr sp: spVar tos: tosVar hasTos: hasTos [

	| r tosArg |
	r := tg next: 'jt'.
	tosArg := hasTos
		          ifTrue: [ tosVar ]
		          ifFalse: [ 'poison' ].
	bLines add:
		'  ' , r , ' = musttail call ' , ccStr
		, 'i64 @__vm_hole_target(ptr %vm, ptr %ip, ptr ' , spVar
		, ', ptr %fp, i64 ' , tosArg , ', i64 %method)'.
	bLines add: '  ret i64 ' , r
]

{ #category : 'emitting' }
LLVMPass2HoleHelpers class >> emitRsbCallInto: bLines tg: tg target: target entryPtr: pEnt cip: cip curSp: curSp rcvr: rcvr cm: cm indirectReg: indirectReg [
	"Emit a hardware-RSB-predicted indirect call into a callee's Entry-1 prologue or quick-primitive stub.
	 Answer `{ osp . ofp . otos . om }`."

	| res osp ofp otos om rty ent |
	res := tg next: 'res'.
	osp := tg next: 'osp'.
	ofp := tg next: 'ofp'.
	otos := tg next: 'otos'.
	om := tg next: 'om'.
	(target = 'x86_64' and: [ indirectReg not ])
		ifTrue: [
			rty := '{ ptr, ptr, i64, i64, ptr }'.
			bLines add:
				'  ' , res , ' = call ' , rty , ' asm sideeffect "callq *$5", "'
				, self x64RsbCallConstraints , '"(ptr elementtype(ptr) ' , pEnt
				, ', ptr %vm, ptr ' , cip , ', ptr ' , curSp , ', ptr %fp, i64 '
				, rcvr , ', i64 ' , cm , ')' ]
		ifFalse: [
			target = 'x86_64'
				ifTrue: [
					ent := tg next: 'ent'.
					rty := '{ ptr, ptr, i64, i64, i64, ptr }'.
					bLines add: '  ' , ent , ' = load ptr, ptr ' , pEnt , ', align 8'.
					bLines add:
						'  ' , res , ' = call ' , rty , ' asm sideeffect "callq *$6", "'
						, self x64RsbCallRegConstraints , '"(ptr ' , ent
						, ', ptr %vm, ptr ' , cip , ', ptr ' , curSp , ', ptr %fp, i64 '
						, rcvr , ', i64 ' , cm , ')' ]
				ifFalse: [
					ent := tg next: 'ent'.
					rty := '{ ptr, ptr, i64, i64, ptr, ptr }'.
					bLines add: '  ' , ent , ' = load ptr, ptr ' , pEnt , ', align 8'.
					bLines add:
						'  ' , res , ' = call ' , rty
						, ' asm sideeffect "str x30, [sp, #-16]!\0A\09blr $6\0A\09ldr x30, [sp], #16", "'
						, self a64RsbCallConstraints , '"(ptr ' , ent , ', ptr %vm, ptr '
						, cip , ', ptr ' , curSp , ', ptr %fp, i64 ' , rcvr , ', i64 '
						, cm , ')' ] ].
	bLines add: '  ' , osp , ' = extractvalue ' , rty , ' ' , res , ', 0'.
	bLines add: '  ' , ofp , ' = extractvalue ' , rty , ' ' , res , ', 1'.
	bLines add: '  ' , otos , ' = extractvalue ' , rty , ' ' , res , ', 2'.
	bLines add: '  ' , om , ' = extractvalue ' , rty , ' ' , res , ', 3'.
	^ { osp. ofp. otos. om }
]

{ #category : 'emitting' }
LLVMPass2HoleHelpers class >> emitRsbCallInto: bLines tg: tg target: target entryPtr: pEnt cip: cip curSp: curSp rcvr: rcvr cm: cm [

	^ self
		  emitRsbCallInto: bLines
		  tg: tg
		  target: target
		  entryPtr: pEnt
		  cip: cip
		  curSp: curSp
		  rcvr: rcvr
		  cm: cm
		  indirectReg: false
]

{ #category : 'emitting' }
LLVMPass2HoleHelpers class >> emitSendPicInto: bLines tg: tg cc: ccStr target: target curSp: inSp curTos: curTos hasTos: hasTos nargsArg: nargsArg isSpecial: isSpecialBoolean [

	| fixedNargs curSp rcvr spPop spFl pr na64Ld tag tag32 isImm lPtr lProbe entryBlk rp rh rci rtag c0 h0 lHit0 lCold cip0 pCm0 cm0 pEnt0 ft0 rsb rC |
	fixedNargs := (nargsArg isEmpty not and: [ nargsArg allSatisfy: [ :ch | ch isDigit ] ])
		              ifTrue: [ nargsArg asInteger ]
		              ifFalse: [ nil ].
	curSp := inSp.
	fixedNargs = 0
		ifTrue: [
			hasTos
				ifTrue: [ rcvr := curTos ]
				ifFalse: [
					rcvr := tg next: 'rcvr'.
					spPop := tg next: 'sppop'.
					bLines add: '  ' , rcvr , ' = load i64, ptr ' , curSp , ', align 8'.
					bLines add: '  ' , spPop , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 1'.
					curSp := spPop ] ]
		ifFalse: [
			hasTos ifTrue: [
				spFl := tg next: 'spfl'.
				bLines add: '  ' , spFl , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 -1'.
				bLines add: '  store i64 ' , curTos , ', ptr ' , spFl , ', align 8'.
				curSp := spFl ].
			fixedNargs
				ifNotNil: [
					pr := tg next: 'pr'.
					rcvr := tg next: 'rcvr'.
					bLines add: '  ' , pr , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 ' , fixedNargs printString.
					bLines add: '  ' , rcvr , ' = load i64, ptr ' , pr , ', align 8' ]
				ifNil: [
					na64Ld := tg next: 'na64'.
					pr := tg next: 'pr'.
					rcvr := tg next: 'rcvr'.
					bLines add: '  ' , na64Ld , ' = zext i32 ' , nargsArg , ' to i64'.
					bLines add: '  ' , pr , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 ' , na64Ld.
					bLines add: '  ' , rcvr , ' = load i64, ptr ' , pr , ', align 8' ] ].
	tag := tg next: 'tag'.
	tag32 := tg next: 'tag32'.
	isImm := tg next: 'isimm'.
	lPtr := tg label: 'pptr'.
	lProbe := tg label: 'pprobe'.
	entryBlk := tg label: 'pent'.
	bLines add: '  br label %' , entryBlk.
	bLines add: entryBlk , ':'.
	bLines add: '  ' , tag , ' = and i64 ' , rcvr , ', 7'.
	bLines add: '  ' , tag32 , ' = trunc i64 ' , tag , ' to i32'.
	bLines add: '  ' , isImm , ' = icmp ne i64 ' , tag , ', 0'.
	bLines add: '  br i1 ' , isImm , ', label %' , lProbe , ', label %' , lPtr.
	bLines add: lPtr , ':'.
	rp := tg next: 'rp'.
	rh := tg next: 'rh'.
	rci := tg next: 'rci'.
	bLines add: '  ' , rp , ' = inttoptr i64 ' , rcvr , ' to ptr'.
	bLines add: '  ' , rh , ' = load i32, ptr ' , rp , ', align 4'.
	bLines add: '  ' , rci , ' = and i32 ' , rh , ', 4194303'.
	bLines add: '  br label %' , lProbe.
	bLines add: lProbe , ':'.
	rtag := tg next: 'rtag'.
	c0 := tg next: 'c0'.
	h0 := tg next: 'h0'.
	lHit0 := tg label: 'phit0'.
	lCold := tg label: 'pcold'.
	bLines add: '  ' , rtag , ' = phi i32 [ ' , tag32 , ', %' , entryBlk , ' ], [ ' , rci , ', %' , lPtr , ' ]'.
	bLines add: '  ' , c0 , ' = load i32, ptr @__vm_hole_pic0, align 4'.
	bLines add: '  ' , h0 , ' = icmp eq i32 ' , c0 , ', ' , rtag.
	bLines add: '  br i1 ' , h0 , ', label %' , lHit0 , ', label %' , lCold , ', !prof !0'.
	bLines add: lHit0 , ':'.
	cip0 := self emitCurIpInto: bLines tg: tg target: target holeName: 'caller_ip_off'.
	pCm0 := tg next: 'pcm0'.
	cm0 := tg next: 'cm0'.
	pEnt0 := tg next: 'pent0'.
	ft0 := tg next: 'ft0'.
	bLines add: '  ' , pCm0 , ' = getelementptr inbounds i8, ptr @__vm_hole_pic0, i64 8'.
	bLines add: '  ' , cm0 , ' = load i64, ptr ' , pCm0 , ', align 8'.
	bLines add: '  ' , pEnt0 , ' = getelementptr inbounds i8, ptr @__vm_hole_pic0, i64 16'.
	rsb := self
		       emitRsbCallInto: bLines
		       tg: tg
		       target: target
		       entryPtr: pEnt0
		       cip: cip0
		       curSp: curSp
		       rcvr: rcvr
		       cm: cm0.
	bLines add:
		'  ' , ft0 , ' = musttail call ' , ccStr
		, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr poison, ptr ' , (rsb at: 1)
		, ', ptr ' , (rsb at: 2) , ', i64 ' , (rsb at: 3) , ', i64 ' , (rsb at: 4) , ')'.
	bLines add: '  ret i64 ' , ft0.
	bLines add: lCold , ':'.
	rC := tg next: 'rcold'.
	bLines add:
		'  ' , rC , ' = musttail call ' , ccStr
		, 'i64 @__vm_hole_cold(ptr %vm, ptr %ip, ptr ' , curSp , ', ptr %fp, i64 '
		, rcvr , ', i64 %method)'.
	bLines add: '  ret i64 ' , rC
]

{ #category : 'declarations' }
LLVMPass2HoleHelpers class >> makeHoleDeclsCc: ccStr target: target [

	^ String streamContents: [ :s |
		  s
			  lf;
			  nextPutAll: '; Symbolic Copy-and-Patch relocation holes (RIP-relative into adjacent RW pool on x86-64;'; lf;
			  nextPutAll: '; ADRP+LDR on AArch64; zero raw heap oops in RX code pages):'; lf;
			  nextPutAll: '@__vm_hole_imm0                      = external dso_local global i32'; lf;
			  nextPutAll: '@__vm_hole_imm1                      = external dso_local global i32'; lf;
			  nextPutAll: '@__vm_hole_cur_ip_off                = external dso_local global i32'; lf;
			  nextPutAll: '@__vm_hole_caller_ip_off             = external dso_local global i32'; lf;
			  nextPutAll: '@__vm_hole_target_ip_off             = external dso_local global i32'; lf;
			  nextPutAll: '@__vm_hole_lit_off                   = external dso_local global i32'; lf;
			  nextPutAll: '@__vm_hole_pic0                      = external dso_local global [128 x i8]'; lf;
			  nextPutAll: '@__vm_hole_self                      = external dso_local global i8'; lf;
			  nextPutAll: '@__vm_hole_next_pc                   = external dso_local global i8'; lf.
		  target = 'x86_64' ifTrue: [
			  s
				  lf;
				  nextPutAll: '; Direct inline imm32/disp32 relocation holes on x86-64 (zero u32_pool memory loads!):'; lf;
				  nextPutAll: '@__vm_imm_imm0                       = external dso_local global i8, !absolute_symbol !4'; lf;
				  nextPutAll: '@__vm_imm_imm1                       = external dso_local global i8, !absolute_symbol !4'; lf;
				  nextPutAll: '@__vm_imm_cur_ip_off                 = external dso_local global i8, !absolute_symbol !5'; lf;
				  nextPutAll: '@__vm_imm_caller_ip_off              = external dso_local global i8, !absolute_symbol !5'; lf;
				  nextPutAll: '@__vm_imm_target_ip_off              = external dso_local global i8, !absolute_symbol !5'; lf;
				  nextPutAll: '@__vm_imm_lit_off                    = external dso_local global i8, !absolute_symbol !5'; lf ].
		  s
			  lf;
			  nextPutAll: '@__vm_hole_thunk_generic_s0          = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_thunk_generic_s1          = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_thunk_arith_mixed_s0      = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_thunk_arith_mixed_s1      = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_thunk_float_box           = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_thunk_marry_this_context  = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_thunk_marry_for_closure   = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_thunk_marry_fcl_s0        = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_thunk_marry_fcl_s1        = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_thunk_context_ivar        = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_thunk_overflow            = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_thunk_events              = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_thunk_return              = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_thunk_caller_return       = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_thunk_return_miss         = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_thunk_pic_miss            = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_thunk_mega_send_0         = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_thunk_mega_send_1         = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_thunk_mega_send_2         = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_send_0                    = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_send_1                    = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_send_2                    = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_send_dyn                  = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_send_super                = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_closure_0                 = external dso_local global ptr'; lf;
			  nextPutAll: '@__vm_hole_closure_1                 = external dso_local global ptr'; lf;
			  lf;
			  nextPutAll: 'declare '; nextPutAll: ccStr; nextPutAll: 'i64 @__vm_hole_fallthrough(ptr, ptr, ptr, ptr, i64, i64)'; lf;
			  nextPutAll: 'declare '; nextPutAll: ccStr; nextPutAll: 'i64 @__vm_hole_target(ptr, ptr, ptr, ptr, i64, i64)'; lf;
			  nextPutAll: 'declare '; nextPutAll: ccStr; nextPutAll: 'i64 @__vm_hole_cold(ptr, ptr, ptr, ptr, i64, i64)'; lf ]
]

{ #category : 'declarations' }
LLVMPass2HoleHelpers class >> targetHeaderFor: target [

	target = 'x86_64' ifTrue: [
		^ 'target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"'
		  , String lf
		  , 'target triple = "x86_64-unknown-linux-gnu"'
		  , String lf ].
	target = 'aarch64' ifTrue: [
		^ 'target datalayout = "e-m:e-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128"'
		  , String lf
		  , 'target triple = "aarch64-unknown-linux-gnu"'
		  , String lf ].
	self error: 'Unsupported Pass-2 target: ' , target printString
]

{ #category : 'constants' }
LLVMPass2HoleHelpers class >> x64RsbCallConstraints [

	^ '={r12},={rbx},={r14},={rsi},={rbp},*m,{r13},{rbp},{r12},{rbx},{r14},{rsi},~{rax},~{rcx},~{rdx},~{rdi},~{r8},~{r9},~{r10},~{r11},~{r15},~{xmm0},~{xmm1},~{xmm2},~{xmm3},~{xmm4},~{xmm5},~{xmm6},~{xmm7},~{xmm8},~{xmm9},~{xmm10},~{xmm11},~{xmm12},~{xmm13},~{xmm14},~{xmm15},~{dirflag},~{fpsr},~{flags},~{memory}'
]

{ #category : 'constants' }
LLVMPass2HoleHelpers class >> x64RsbCallRegConstraints [

	^ '={r12},={rbx},={r14},={rsi},={rax},={rbp},{rax},{r13},{rbp},{r12},{rbx},{r14},{rsi},~{rcx},~{rdx},~{rdi},~{r8},~{r9},~{r10},~{r11},~{r15},~{xmm0},~{xmm1},~{xmm2},~{xmm3},~{xmm4},~{xmm5},~{xmm6},~{xmm7},~{xmm8},~{xmm9},~{xmm10},~{xmm11},~{xmm12},~{xmm13},~{xmm14},~{xmm15},~{dirflag},~{fpsr},~{flags},~{memory}'
]
