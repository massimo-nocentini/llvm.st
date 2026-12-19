"
I emit M7 Layer B inline fast paths for whitelisted known-selector literal sends (`0..10`: `byteAt:`, `basicAt:`, `basicAt:put:`, `byteAt:put:`, `bitXor:`, `min:`, `max:`, `between:and:`, `sqrt`, `squared`, `asFloat`) in `LLVMAOTMethodLowering`.

Every emitted path verifies selector identity via `@llvmir_aot_ksel[kindId]` + `@llvmir_aot_verify_ksel` and `vm->aotSelFlags & (1 << kindId)` before executing inline Spur64 fast-path IR, branching cleanly to `fallbackBlock` on any guard, tag, immutability, write-barrier, bounds, or overflow failure.
"
Class {
	#name : 'LLVMAOTKnownSendEmitter',
	#superclass : 'LLVMAOTEmitterBase',
	#category : 'LLVM-AOT',
	#package : 'LLVM-AOT'
}

{ #category : 'public' }
LLVMAOTKnownSendEmitter >> tryLowerKnownSend: ins inDepth: inDepth kindId: kindId rcvrType: rcvrTypeOrNil argTypes: argTypesArray nextBlock: nextBlk fallbackBlock: fallbackBlk [
	"Emit an inline Layer B fast path for known-selector literal send `ins` (`kindId` in 0..10).
	Return true if emitted (branching to `nextBlk` on success or `fallbackBlk` on guard/bounds failure), or false if skipped."

	| expNargs rawArgs rType normArgs surviving |
	expNargs := self expectedNArgsForKind: kindId.
	expNargs ifNil: [ ^ false ].
	rawArgs := argTypesArray ifNil: [ #(  ) ].
	rawArgs size = expNargs ifFalse: [ ^ false ].
	inDepth >= (expNargs + 1) ifFalse: [ ^ false ].

	rType := rcvrTypeOrNil ifNotNil: [ :t | t asString ].
	normArgs := rawArgs collect: [ :t | t ifNotNil: [ :s | s asString ] ].
	(self isCompatibleKindId: kindId rcvrType: rType argTypes: normArgs) ifFalse: [ ^ false ].

	self
		emitKnownSendGuardForLiteralIndex: ins sendLiteralIndex
		kindId: kindId
		fallbackBlock: fallbackBlk.

	surviving := inDepth - expNargs - 1.
	self
		dispatchKnownSendKind: kindId
		inDepth: inDepth
		surviving: surviving
		rcvrType: rType
		argTypes: normArgs
		nextBlock: nextBlk
		fallbackBlock: fallbackBlk.
	^ true
]

{ #category : 'private - dispatch' }
LLVMAOTKnownSendEmitter >> dispatchKnownSendKind: kindId inDepth: inDepth surviving: surviving rcvrType: rType argTypes: normArgs nextBlock: nextBlk fallbackBlock: fallbackBlk [

	kindId = 0 ifTrue: [
		^ self
			  emitKnownByteAtInDepth: inDepth
			  surviving: surviving
			  rcvrType: rType
			  argType: normArgs first
			  nextBlock: nextBlk
			  fallbackBlock: fallbackBlk ].
	kindId = 1 ifTrue: [
		^ self
			  emitKnownBasicAtInDepth: inDepth
			  surviving: surviving
			  rcvrType: rType
			  argType: normArgs first
			  nextBlock: nextBlk
			  fallbackBlock: fallbackBlk ].
	kindId = 2 ifTrue: [
		^ self
			  emitKnownBasicAtPutInDepth: inDepth
			  surviving: surviving
			  rcvrType: rType
			  argTypes: normArgs
			  nextBlock: nextBlk
			  fallbackBlock: fallbackBlk ].
	kindId = 3 ifTrue: [
		^ self
			  emitKnownByteAtPutInDepth: inDepth
			  surviving: surviving
			  rcvrType: rType
			  argTypes: normArgs
			  nextBlock: nextBlk
			  fallbackBlock: fallbackBlk ].
	kindId = 4 ifTrue: [
		^ self
			  emitKnownBitXorInDepth: inDepth
			  surviving: surviving
			  rcvrType: rType
			  argType: normArgs first
			  nextBlock: nextBlk
			  fallbackBlock: fallbackBlk ].
	(kindId = 5 or: [ kindId = 6 ]) ifTrue: [
		^ self
			  emitKnownMinMaxInDepth: inDepth
			  surviving: surviving
			  isMin: kindId = 5
			  rcvrType: rType
			  argType: normArgs first
			  nextBlock: nextBlk
			  fallbackBlock: fallbackBlk ].
	kindId = 7 ifTrue: [
		^ self
			  emitKnownBetweenAndInDepth: inDepth
			  surviving: surviving
			  rcvrType: rType
			  argTypes: normArgs
			  nextBlock: nextBlk
			  fallbackBlock: fallbackBlk ].
	kindId = 8 ifTrue: [
		^ self
			  emitKnownSqrtInDepth: inDepth
			  surviving: surviving
			  rcvrType: rType
			  nextBlock: nextBlk
			  fallbackBlock: fallbackBlk ].
	kindId = 9 ifTrue: [
		^ self
			  emitKnownSquaredInDepth: inDepth
			  surviving: surviving
			  rcvrType: rType
			  nextBlock: nextBlk
			  fallbackBlock: fallbackBlk ].
	kindId = 10 ifTrue: [
		^ self
			  emitKnownAsFloatInDepth: inDepth
			  surviving: surviving
			  rcvrType: rType
			  nextBlock: nextBlk
			  fallbackBlock: fallbackBlk ].
	self error: 'Unsupported known-send kindId ' , kindId asString
]

{ #category : 'private - validation' }
LLVMAOTKnownSendEmitter >> expectedNArgsForKind: kindId [

	(kindId isInteger and: [ kindId between: 0 and: 10 ]) ifFalse: [ ^ nil ].
	^ #( 1 1 2 2 1 1 1 2 0 0 0 ) at: kindId + 1
]

{ #category : 'private - validation' }
LLVMAOTKnownSendEmitter >> isCompatibleKindId: kindId rcvrType: rType argTypes: argTypes [

	| isSmiOrNil isBytesOrNil isIndexableOrNil |
	isSmiOrNil := [ :t | t isNil or: [ t = 'SmallInteger' ] ].
	isBytesOrNil := [ :t | t isNil or: [ t = 'ByteString' or: [ t = 'ByteArray' ] ] ].
	isIndexableOrNil := [ :t |
		t isNil or: [ #( 'Array' 'ByteArray' 'ByteString' 'WordArray' ) includes: t ] ].

	kindId = 0 ifTrue: [
		^ (isBytesOrNil value: rType) and: [ isSmiOrNil value: argTypes first ] ].
	kindId = 1 ifTrue: [
		^ (isIndexableOrNil value: rType) and: [ isSmiOrNil value: argTypes first ] ].
	kindId = 2 ifTrue: [
		(isIndexableOrNil value: rType) ifFalse: [ ^ false ].
		(isSmiOrNil value: argTypes first) ifFalse: [ ^ false ].
		(#( 'ByteString' 'ByteArray' 'WordArray' ) includes: rType) ifTrue: [
			^ isSmiOrNil value: argTypes second ].
		^ true ].
	kindId = 3 ifTrue: [
		^ (isBytesOrNil value: rType)
			  and: [ (isSmiOrNil value: argTypes first)
			  and: [ isSmiOrNil value: argTypes second ] ] ].
	kindId = 4 ifTrue: [
		^ (isSmiOrNil value: rType) and: [ isSmiOrNil value: argTypes first ] ].
	(kindId = 5 or: [ kindId = 6 ]) ifTrue: [
		| aType smiOk sfOk |
		aType := argTypes first.
		smiOk := (isSmiOrNil value: rType) and: [ isSmiOrNil value: aType ].
		sfOk := (rType isNil or: [ rType = 'SmallFloat64' ])
			        and: [ aType isNil or: [ aType = 'SmallFloat64' ] ].
		^ smiOk or: [ sfOk ] ].
	kindId = 7 ifTrue: [
		^ (isSmiOrNil value: rType)
			  and: [ (isSmiOrNil value: argTypes first)
			  and: [ isSmiOrNil value: argTypes second ] ] ].
	kindId = 8 ifTrue: [ ^ rType isNil or: [ rType = 'SmallFloat64' ] ].
	kindId = 9 ifTrue: [ ^ rType isNil or: [ rType = 'SmallInteger' or: [ rType = 'SmallFloat64' ] ] ].
	kindId = 10 ifTrue: [ ^ isSmiOrNil value: rType ].
	^ false
]

{ #category : 'private - guards' }
LLVMAOTKnownSendEmitter >> emitKnownSendGuardForLiteralIndex: litIdx kindId: kindId fallbackBlock: fallbackBlk [

	| b selVal kselGlobal ksPtr ksVal verifyBlk fastBlk bodyBlk |
	b := self builder.
	kselGlobal := LLVMAOTRuntimeABI declareKselGlobalOn: self module.
	LLVMAOTRuntimeABI declareVerifyKselOn: self module.

	selVal := self loadLiteralSelectorAt: litIdx.
	ksPtr := b
		         gepStruct: (LLVMType array: 16 of: LLVMType i64)
		         ptr: kselGlobal
		         indices: {
				         (LLVMValue i64: 0).
				         (LLVMValue i64: kindId) }.
	ksVal := b load: LLVMType i64 from: ksPtr align: 8.

	verifyBlk := self function appendBlock: 'ks_ver'.
	fastBlk := self function appendBlock: 'ks_fast'.
	bodyBlk := self function appendBlock: 'ks_body'.
	b condBr: (b icmp: #eq lhs: selVal rhs: ksVal) then: fastBlk else: verifyBlk.

	b positionAtEnd: verifyBlk.
	self
		emitKnownSendVerifyKsel: selVal
		kindId: kindId
		fastBlock: fastBlk
		fallbackBlock: fallbackBlk.

	b positionAtEnd: fastBlk.
	self
		emitKnownSendCheckSelFlagsKindId: kindId
		bodyBlock: bodyBlk
		fallbackBlock: fallbackBlk.

	b positionAtEnd: bodyBlk
]

{ #category : 'private - guards' }
LLVMAOTKnownSendEmitter >> emitKnownSendCheckSelFlagsKindId: kindId bodyBlock: bodyBlk fallbackBlock: fallbackBlk [

	| b sfVal sfBit |
	b := self builder.
	sfVal := LLVMAOTRuntimeABI
		         emitLoadAotSelFlagsOn: b
		         vm: self vmArg
		         layout: self targetLayout.
	sfBit := b and: sfVal and: (LLVMValue i32: (1 bitShift: kindId)).
	b
		condBr: (b icmp: #ne lhs: sfBit rhs: (LLVMValue i32: 0))
		then: bodyBlk
		else: fallbackBlk
]

{ #category : 'private - guards' }
LLVMAOTKnownSendEmitter >> emitKnownSendVerifyKsel: selVal kindId: kindId fastBlock: fastBlk fallbackBlock: fallbackBlk [

	| b kv |
	b := self builder.
	kv := b
		      call: 'llvmir_aot_verify_ksel'
		      returnType: LLVMType i32
		      args: {
				      self vmArg.
				      selVal.
				      (LLVMValue i32: kindId) }
		      name: 'ksv'.
	b
		condBr: (b icmp: #ne lhs: kv rhs: (LLVMValue i32: 0))
		then: fastBlk
		else: fallbackBlk
]

{ #category : 'private - guards' }
LLVMAOTKnownSendEmitter >> loadLiteralSelectorAt: litIdx [

	| b curMethod methodPtr selPtr |
	b := self builder.
	curMethod := self loadMethod.
	methodPtr := b intToPtr: curMethod type: LLVMType ptr.
	selPtr := b gepI8: methodPtr offset: (LLVMAOTFrameModel literalByteOffset: litIdx).
	^ b load: LLVMType i64 from: selPtr align: 8
]

{ #category : 'private - helpers' }
LLVMAOTKnownSendEmitter >> emitCheckBounds: idx length: lenVal failBlock: fallbackBlk nextBlockName: blkName [

	| b inb okBlk |
	b := self builder.
	inb := b icmp: #ult lhs: idx rhs: lenVal.
	okBlk := self function appendBlock: blkName.
	b condBr: inb then: okBlk else: fallbackBlk.
	b positionAtEnd: okBlk
]

{ #category : 'private - helpers' }
LLVMAOTKnownSendEmitter >> emitCheckMutableHeader32: hdr32Val failBlock: fallbackBlk [

	| b imm mut mutBlk |
	b := self builder.
	imm := b and: hdr32Val and: (LLVMValue i32: LLVMAOTFrameModel spurImmutableBit).
	mut := b icmp: #eq lhs: imm rhs: (LLVMValue i32: 0).
	mutBlk := self function appendBlock: 'ks_mut'.
	b condBr: mut then: mutBlk else: fallbackBlk.
	b positionAtEnd: mutBlk
]

{ #category : 'private - helpers' }
LLVMAOTKnownSendEmitter >> emitCheckPointer: oopVal failBlock: fallbackBlk [

	| b tag isPtr ptrBlk |
	b := self builder.
	tag := b and: oopVal and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask).
	isPtr := b icmp: #eq lhs: tag rhs: (LLVMValue i64: 0).
	ptrBlk := self function appendBlock: 'ks_ptr'.
	b condBr: isPtr then: ptrBlk else: fallbackBlk.
	b positionAtEnd: ptrBlk.
	^ b intToPtr: oopVal type: LLVMType ptr
]

{ #category : 'private - helpers' }
LLVMAOTKnownSendEmitter >> emitCheckSmallFloat: oopVal knownType: typeStrOrNil failBlock: fallbackBlk [

	| b tag ok okBlk |
	typeStrOrNil = 'SmallFloat64' ifTrue: [ ^ self ].
	b := self builder.
	tag := b and: oopVal and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask).
	ok := b icmp: #eq lhs: tag rhs: (LLVMValue i64: LLVMAOTFrameModel spurSmallFloatTag).
	okBlk := self function appendBlock: 'ks_sf_ok'.
	b condBr: ok then: okBlk else: fallbackBlk.
	b positionAtEnd: okBlk
]

{ #category : 'private - helpers' }
LLVMAOTKnownSendEmitter >> emitCheckSmi: oopVal knownType: typeStrOrNil failBlock: fallbackBlk [

	| b tag ok okBlk |
	typeStrOrNil = 'SmallInteger' ifTrue: [ ^ self ].
	b := self builder.
	tag := b and: oopVal and: (LLVMValue i64: LLVMAOTFrameModel spurSmiTag).
	ok := b icmp: #ne lhs: tag rhs: (LLVMValue i64: 0).
	okBlk := self function appendBlock: 'ks_smi_ok'.
	b condBr: ok then: okBlk else: fallbackBlk.
	b positionAtEnd: okBlk
]

{ #category : 'private - helpers' }
LLVMAOTKnownSendEmitter >> emitMatchesWordClassIndex: ciVal [

	| b wordCi notInvalid matches |
	b := self builder.
	wordCi := self loadVmClassIdxAt: self targetLayout offAotWordArrayClassIdx.
	notInvalid := b icmp: #ne lhs: wordCi rhs: (LLVMValue i32: -1).
	matches := b icmp: #eq lhs: ciVal rhs: wordCi.
	^ b and: notInvalid and: matches
]

{ #category : 'private - helpers' }
LLVMAOTKnownSendEmitter >> emitSpurLengthFromSlots: numSlots header64: hdr64 elementKind: kindSymbol [

	| b nsScaled fsh odd |
	kindSymbol == #array ifTrue: [ ^ numSlots ].
	b := self builder.
	kindSymbol == #bytes ifTrue: [
		nsScaled := b shl: numSlots by: (LLVMValue i64: 3).
		fsh := b lshr: hdr64 by: (LLVMValue i64: LLVMAOTFrameModel spurFormatShift).
		odd := b and: fsh and: (LLVMValue i64: 7).
		^ b sub: nsScaled and: odd ].
	nsScaled := b shl: numSlots by: (LLVMValue i64: 1).
	fsh := b lshr: hdr64 by: (LLVMValue i64: LLVMAOTFrameModel spurFormatShift).
	odd := b and: fsh and: (LLVMValue i64: 1).
	^ b sub: nsScaled and: odd
]

{ #category : 'private - helpers' }
LLVMAOTKnownSendEmitter >> emitSpurLengthObjectPtr: objPtr header64: hdr64OrNil elementKind: kindSymbol [

	| hdr64 ns |
	hdr64 := hdr64OrNil ifNil: [ self builder load: LLVMType i64 from: objPtr align: 8 ].
	ns := LLVMAOTRuntimeABI
		      emitSpurNumSlotsOn: self builder
		      function: self function
		      objectPtr: objPtr
		      header64: hdr64.
	^ {
		  hdr64.
		  (self emitSpurLengthFromSlots: ns header64: hdr64 elementKind: kindSymbol) }
]

{ #category : 'private - helpers' }
LLVMAOTKnownSendEmitter >> emitZeroBasedIndexFromSmi: ixOop knownType: ixTypeOrNil failBlock: fallbackBlk [

	| b ixn |
	self emitCheckSmi: ixOop knownType: ixTypeOrNil failBlock: fallbackBlk.
	b := self builder.
	ixn := b ashr: ixOop by: (LLVMValue i64: 3).
	^ b sub: ixn and: (LLVMValue i64: 1)
]

{ #category : 'private - helpers' }
LLVMAOTKnownSendEmitter >> finishWithResult: resultOop surviving: surviving nextBlock: nextBlk [

	self store: resultOop toStackAt: surviving + 1.
	self builder br: nextBlk
]

{ #category : 'private - helpers' }
LLVMAOTKnownSendEmitter >> loadVmClassIdxAt: byteOffset [

	^ self builder
		  load: LLVMType i32
		  from: (self builder gepI8: self vmArg offset: byteOffset)
		  align: 4
]

{ #category : 'private - memory' }
LLVMAOTKnownSendEmitter >> emitResolveByteReceiver: rv knownType: rType fallbackBlock: fallbackBlk [

	| b ra hdr64 hdr32 ci bstrCi barrCi ok clsBlk len |
	b := self builder.
	(rType = 'ByteString' or: [ rType = 'ByteArray' ]) ifTrue: [
		| pair |
		ra := b intToPtr: rv type: LLVMType ptr.
		pair := self emitSpurLengthObjectPtr: ra header64: nil elementKind: #bytes.
		hdr32 := b trunc: pair first to: LLVMType i32.
		^ { ra. hdr32. pair second } ].

	ra := self emitCheckPointer: rv failBlock: fallbackBlk.
	hdr64 := b load: LLVMType i64 from: ra align: 8.
	hdr32 := b trunc: hdr64 to: LLVMType i32.
	ci := b and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	bstrCi := self loadVmClassIdxAt: self targetLayout offAotByteStringClassIdx.
	barrCi := self loadVmClassIdxAt: self targetLayout offAotByteArrayClassIdx.
	ok := b
		      or: (b icmp: #eq lhs: ci rhs: bstrCi)
		      and: (b icmp: #eq lhs: ci rhs: barrCi).
	clsBlk := self function appendBlock: 'ks_bcls'.
	b condBr: ok then: clsBlk else: fallbackBlk.

	b positionAtEnd: clsBlk.
	len := (self emitSpurLengthObjectPtr: ra header64: hdr64 elementKind: #bytes) second.
	^ { ra. hdr32. len }
]

{ #category : 'private - memory' }
LLVMAOTKnownSendEmitter >> emitLoadByteElementFrom: ra index: idx [

	| b ep b8 b64 bsh |
	b := self builder.
	ep := b gepI8: (b gepI8: ra offset: idx) offset: 8.
	b8 := b load: LLVMType i8 from: ep align: 1.
	b64 := b zext: b8 to: LLVMType i64.
	bsh := b shl: b64 by: (LLVMValue i64: 3).
	^ b or: bsh and: (LLVMValue i64: LLVMAOTFrameModel spurSmiTag)
]

{ #category : 'private - memory' }
LLVMAOTKnownSendEmitter >> emitLoadPointerElementFrom: ra index: idx [

	| b bo ep |
	b := self builder.
	bo := b shl: idx by: (LLVMValue i64: 3).
	ep := b gepI8: (b gepI8: ra offset: bo) offset: 8.
	^ b load: LLVMType i64 from: ep align: 8
]

{ #category : 'private - memory' }
LLVMAOTKnownSendEmitter >> emitLoadWordElementFrom: ra index: idx [

	| b bo ep w32 w64 wsh |
	b := self builder.
	bo := b shl: idx by: (LLVMValue i64: 2).
	ep := b gepI8: (b gepI8: ra offset: bo) offset: 8.
	w32 := b load: LLVMType i32 from: ep align: 4.
	w64 := b zext: w32 to: LLVMType i64.
	wsh := b shl: w64 by: (LLVMValue i64: 3).
	^ b or: wsh and: (LLVMValue i64: LLVMAOTFrameModel spurSmiTag)
]

{ #category : 'private - memory' }
LLVMAOTKnownSendEmitter >> emitStoreArrayElementTo: ra receiverOop: rv header32: hdr32 index: idx value: vv valueType: vType fallbackBlock: fallbackBlk [

	| b wbNeeded stBlk bo ep |
	b := self builder.
	(vType = 'SmallInteger' or: [ vType = 'SmallFloat64' ])
		ifTrue: [
			| pstart rperm |
			pstart := b
				          load: LLVMType i64
				          from: (b gepI8: self vmArg offset: self targetLayout offPermSpaceStart)
				          align: 8.
			rperm := b icmp: #uge lhs: rv rhs: pstart.
			stBlk := self function appendBlock: 'ks_ast'.
			b condBr: rperm then: fallbackBlk else: stBlk.
			b positionAtEnd: stBlk ]
		ifFalse: [
			wbNeeded := LLVMAOTRuntimeABI
				            emitNeedsWriteBarrierOn: b
				            function: self function
				            layout: self targetLayout
				            vm: self vmArg
				            receiver: rv
				            header32: hdr32
				            value: vv.
			stBlk := self function appendBlock: 'ks_ast'.
			b condBr: wbNeeded then: fallbackBlk else: stBlk.
			b positionAtEnd: stBlk ].
	bo := b shl: idx by: (LLVMValue i64: 3).
	ep := b gepI8: (b gepI8: ra offset: bo) offset: 8.
	b store: vv to: ep align: 8
]

{ #category : 'private - memory' }
LLVMAOTKnownSendEmitter >> emitStoreByteValue: vv valueType: vType to: ra index: idx fallbackBlock: fallbackBlk [

	| b vn vok stBlk vb ep |
	self emitCheckSmi: vv knownType: vType failBlock: fallbackBlk.
	b := self builder.
	vn := b ashr: vv by: (LLVMValue i64: 3).
	vok := b icmp: #ult lhs: vn rhs: (LLVMValue i64: 256).
	stBlk := self function appendBlock: 'ks_bst'.
	b condBr: vok then: stBlk else: fallbackBlk.
	b positionAtEnd: stBlk.
	vb := b trunc: vn to: LLVMType i8.
	ep := b gepI8: (b gepI8: ra offset: idx) offset: 8.
	b store: vb to: ep align: 1
]

{ #category : 'private - memory' }
LLVMAOTKnownSendEmitter >> emitStoreWordValue: vv valueType: vType to: ra index: idx fallbackBlock: fallbackBlk [

	| b vn vok stBlk vw bo ep |
	self emitCheckSmi: vv knownType: vType failBlock: fallbackBlk.
	b := self builder.
	vn := b ashr: vv by: (LLVMValue i64: 3).
	vok := b icmp: #ule lhs: vn rhs: (LLVMValue i64: 4294967295).
	stBlk := self function appendBlock: 'ks_wst'.
	b condBr: vok then: stBlk else: fallbackBlk.
	b positionAtEnd: stBlk.
	vw := b trunc: vn to: LLVMType i32.
	bo := b shl: idx by: (LLVMValue i64: 2).
	ep := b gepI8: (b gepI8: ra offset: bo) offset: 8.
	b store: vw to: ep align: 4
]

{ #category : 'private - kinds' }
LLVMAOTKnownSendEmitter >> emitKnownByteAtInDepth: inDepth surviving: surviving rcvrType: rType argType: ixType nextBlock: nextBlk fallbackBlock: fallbackBlk [

	| ixv rv idx info res |
	ixv := self loadStackAt: inDepth.
	rv := self loadStackAt: inDepth - 1.
	idx := self emitZeroBasedIndexFromSmi: ixv knownType: ixType failBlock: fallbackBlk.
	info := self emitResolveByteReceiver: rv knownType: rType fallbackBlock: fallbackBlk.
	self emitCheckBounds: idx length: info third failBlock: fallbackBlk nextBlockName: 'ks_ld'.
	res := self emitLoadByteElementFrom: info first index: idx.
	self finishWithResult: res surviving: surviving nextBlock: nextBlk
]

{ #category : 'private - kinds' }
LLVMAOTKnownSendEmitter >> emitKnownBasicAtInDepth: inDepth surviving: surviving rcvrType: rType argType: ixType nextBlock: nextBlk fallbackBlock: fallbackBlk [

	| ixv rv idx |
	ixv := self loadStackAt: inDepth.
	rv := self loadStackAt: inDepth - 1.
	idx := self emitZeroBasedIndexFromSmi: ixv knownType: ixType failBlock: fallbackBlk.
	rType ifNil: [
		^ self
			  emitDynamicBasicAtReceiver: rv
			  index: idx
			  surviving: surviving
			  nextBlock: nextBlk
			  fallbackBlock: fallbackBlk ].
	self
		emitStaticBasicAtReceiver: rv
		receiverType: rType
		index: idx
		surviving: surviving
		nextBlock: nextBlk
		fallbackBlock: fallbackBlk
]

{ #category : 'private - kinds' }
LLVMAOTKnownSendEmitter >> emitStaticBasicAtReceiver: rv receiverType: rType index: idx surviving: surviving nextBlock: nextBlk fallbackBlock: fallbackBlk [

	| ra elemKind pair res |
	ra := self builder intToPtr: rv type: LLVMType ptr.
	elemKind := rType = 'Array'
		            ifTrue: [ #array ]
		            ifFalse: [
			            rType = 'WordArray'
				            ifTrue: [ #words ]
				            ifFalse: [ #bytes ] ].
	pair := self emitSpurLengthObjectPtr: ra header64: nil elementKind: elemKind.
	self emitCheckBounds: idx length: pair second failBlock: fallbackBlk nextBlockName: 'ks_ld'.
	res := rType = 'Array'
		       ifTrue: [ self emitLoadPointerElementFrom: ra index: idx ]
		       ifFalse: [
			       rType = 'WordArray'
				       ifTrue: [ self emitLoadWordElementFrom: ra index: idx ]
				       ifFalse: [ self emitLoadByteElementFrom: ra index: idx ] ].
	self finishWithResult: res surviving: surviving nextBlock: nextBlk
]

{ #category : 'private - kinds' }
LLVMAOTKnownSendEmitter >> emitDynamicBasicAtReceiver: rv index: idx surviving: surviving nextBlock: nextBlk fallbackBlock: fallbackBlk [

	| b ra hdr64 hdr32 ci ns arrCi arrBlk chkByteBlk chkWordBlk wrdBlk len |
	b := self builder.
	ra := self emitCheckPointer: rv failBlock: fallbackBlk.
	hdr64 := b load: LLVMType i64 from: ra align: 8.
	hdr32 := b trunc: hdr64 to: LLVMType i32.
	ci := b and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	ns := LLVMAOTRuntimeABI
		      emitSpurNumSlotsOn: b
		      function: self function
		      objectPtr: ra
		      header64: hdr64.

	arrCi := self loadVmClassIdxAt: self targetLayout offAotArrayClassIdx.
	arrBlk := self function appendBlock: 'ks_arr'.
	chkByteBlk := self function appendBlock: 'ks_chkb'.
	b condBr: (b icmp: #eq lhs: ci rhs: arrCi) then: arrBlk else: chkByteBlk.

	b positionAtEnd: arrBlk.
	self emitCheckBounds: idx length: ns failBlock: fallbackBlk nextBlockName: 'ks_arr_ld'.
	self finishWithResult: (self emitLoadPointerElementFrom: ra index: idx) surviving: surviving nextBlock: nextBlk.

	chkWordBlk := self
		              emitDynamicByteAtCasePtr: ra
		              ci: ci
		              hdr64: hdr64
		              numSlots: ns
		              index: idx
		              surviving: surviving
		              chkBlock: chkByteBlk
		              nextBlock: nextBlk
		              fallbackBlock: fallbackBlk.

	b positionAtEnd: chkWordBlk.
	wrdBlk := self function appendBlock: 'ks_wrd'.
	b condBr: (self emitMatchesWordClassIndex: ci) then: wrdBlk else: fallbackBlk.

	b positionAtEnd: wrdBlk.
	len := self emitSpurLengthFromSlots: ns header64: hdr64 elementKind: #words.
	self emitCheckBounds: idx length: len failBlock: fallbackBlk nextBlockName: 'ks_wrd_ld'.
	self finishWithResult: (self emitLoadWordElementFrom: ra index: idx) surviving: surviving nextBlock: nextBlk
]

{ #category : 'private - kinds' }
LLVMAOTKnownSendEmitter >> emitDynamicByteAtCasePtr: ra ci: ci hdr64: hdr64 numSlots: ns index: idx surviving: surviving chkBlock: chkByteBlk nextBlock: nextBlk fallbackBlock: fallbackBlk [

	| b bstrCi barrCi bytBlk chkWordBlk isB len |
	b := self builder.
	b positionAtEnd: chkByteBlk.
	bstrCi := self loadVmClassIdxAt: self targetLayout offAotByteStringClassIdx.
	barrCi := self loadVmClassIdxAt: self targetLayout offAotByteArrayClassIdx.
	bytBlk := self function appendBlock: 'ks_byt'.
	chkWordBlk := self function appendBlock: 'ks_chkw'.
	isB := b
		       or: (b icmp: #eq lhs: ci rhs: bstrCi)
		       and: (b icmp: #eq lhs: ci rhs: barrCi).
	b condBr: isB then: bytBlk else: chkWordBlk.

	b positionAtEnd: bytBlk.
	len := self emitSpurLengthFromSlots: ns header64: hdr64 elementKind: #bytes.
	self emitCheckBounds: idx length: len failBlock: fallbackBlk nextBlockName: 'ks_byt_ld'.
	self finishWithResult: (self emitLoadByteElementFrom: ra index: idx) surviving: surviving nextBlock: nextBlk.
	^ chkWordBlk
]

{ #category : 'private - kinds' }
LLVMAOTKnownSendEmitter >> emitKnownBasicAtPutInDepth: inDepth surviving: surviving rcvrType: rType argTypes: argTypes nextBlock: nextBlk fallbackBlock: fallbackBlk [

	| vv ixv rv idx |
	vv := self loadStackAt: inDepth.
	ixv := self loadStackAt: inDepth - 1.
	rv := self loadStackAt: inDepth - 2.
	idx := self emitZeroBasedIndexFromSmi: ixv knownType: argTypes first failBlock: fallbackBlk.
	rType ifNil: [
		^ self
			  emitDynamicBasicAtPutReceiver: rv
			  index: idx
			  value: vv
			  surviving: surviving
			  nextBlock: nextBlk
			  fallbackBlock: fallbackBlk ].
	self
		emitStaticBasicAtPutReceiver: rv
		receiverType: rType
		index: idx
		value: vv
		valueType: argTypes second
		surviving: surviving
		nextBlock: nextBlk
		fallbackBlock: fallbackBlk
]

{ #category : 'private - kinds' }
LLVMAOTKnownSendEmitter >> emitStaticBasicAtPutReceiver: rv receiverType: rType index: idx value: vv valueType: vType surviving: surviving nextBlock: nextBlk fallbackBlock: fallbackBlk [

	| b ra elemKind pair hdr32 |
	b := self builder.
	ra := b intToPtr: rv type: LLVMType ptr.
	elemKind := rType = 'Array'
		            ifTrue: [ #array ]
		            ifFalse: [
			            rType = 'WordArray'
				            ifTrue: [ #words ]
				            ifFalse: [ #bytes ] ].
	pair := self emitSpurLengthObjectPtr: ra header64: nil elementKind: elemKind.
	hdr32 := b trunc: pair first to: LLVMType i32.
	self emitCheckMutableHeader32: hdr32 failBlock: fallbackBlk.
	self emitCheckBounds: idx length: pair second failBlock: fallbackBlk nextBlockName: 'ks_inb'.
	rType = 'Array'
		ifTrue: [
			self
				emitStoreArrayElementTo: ra
				receiverOop: rv
				header32: hdr32
				index: idx
				value: vv
				valueType: vType
				fallbackBlock: fallbackBlk ]
		ifFalse: [
			rType = 'WordArray'
				ifTrue: [
					self
						emitStoreWordValue: vv
						valueType: vType
						to: ra
						index: idx
						fallbackBlock: fallbackBlk ]
				ifFalse: [
					self
						emitStoreByteValue: vv
						valueType: vType
						to: ra
						index: idx
						fallbackBlock: fallbackBlk ] ].
	self finishWithResult: vv surviving: surviving nextBlock: nextBlk
]

{ #category : 'private - kinds' }
LLVMAOTKnownSendEmitter >> emitDynamicBasicAtPutReceiver: rv index: idx value: vv surviving: surviving nextBlock: nextBlk fallbackBlock: fallbackBlk [

	| b ra hdr64 hdr32 ci ns arrCi arrBlk chkByteBlk chkWordBlk wrdBlk len |
	b := self builder.
	ra := self emitCheckPointer: rv failBlock: fallbackBlk.
	hdr64 := b load: LLVMType i64 from: ra align: 8.
	hdr32 := b trunc: hdr64 to: LLVMType i32.
	self emitCheckMutableHeader32: hdr32 failBlock: fallbackBlk.
	ci := b and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	ns := LLVMAOTRuntimeABI
		      emitSpurNumSlotsOn: b
		      function: self function
		      objectPtr: ra
		      header64: hdr64.

	arrCi := self loadVmClassIdxAt: self targetLayout offAotArrayClassIdx.
	arrBlk := self function appendBlock: 'ks_arrp'.
	chkByteBlk := self function appendBlock: 'ks_chkbp'.
	b condBr: (b icmp: #eq lhs: ci rhs: arrCi) then: arrBlk else: chkByteBlk.

	b positionAtEnd: arrBlk.
	self emitCheckBounds: idx length: ns failBlock: fallbackBlk nextBlockName: 'ks_arrp_wb'.
	self
		emitStoreArrayElementTo: ra
		receiverOop: rv
		header32: hdr32
		index: idx
		value: vv
		valueType: nil
		fallbackBlock: fallbackBlk.
	self finishWithResult: vv surviving: surviving nextBlock: nextBlk.

	chkWordBlk := self
		              emitDynamicBytePutCasePtr: ra
		              ci: ci
		              hdr64: hdr64
		              numSlots: ns
		              index: idx
		              value: vv
		              surviving: surviving
		              chkBlock: chkByteBlk
		              nextBlock: nextBlk
		              fallbackBlock: fallbackBlk.

	b positionAtEnd: chkWordBlk.
	wrdBlk := self function appendBlock: 'ks_wrdp'.
	b condBr: (self emitMatchesWordClassIndex: ci) then: wrdBlk else: fallbackBlk.

	b positionAtEnd: wrdBlk.
	len := self emitSpurLengthFromSlots: ns header64: hdr64 elementKind: #words.
	self emitCheckBounds: idx length: len failBlock: fallbackBlk nextBlockName: 'ks_wrdp_inb'.
	self emitStoreWordValue: vv valueType: nil to: ra index: idx fallbackBlock: fallbackBlk.
	self finishWithResult: vv surviving: surviving nextBlock: nextBlk
]

{ #category : 'private - kinds' }
LLVMAOTKnownSendEmitter >> emitDynamicBytePutCasePtr: ra ci: ci hdr64: hdr64 numSlots: ns index: idx value: vv surviving: surviving chkBlock: chkByteBlk nextBlock: nextBlk fallbackBlock: fallbackBlk [

	| b bstrCi barrCi bytBlk chkWordBlk isB len |
	b := self builder.
	b positionAtEnd: chkByteBlk.
	bstrCi := self loadVmClassIdxAt: self targetLayout offAotByteStringClassIdx.
	barrCi := self loadVmClassIdxAt: self targetLayout offAotByteArrayClassIdx.
	bytBlk := self function appendBlock: 'ks_bytp'.
	chkWordBlk := self function appendBlock: 'ks_chkwp'.
	isB := b
		       or: (b icmp: #eq lhs: ci rhs: bstrCi)
		       and: (b icmp: #eq lhs: ci rhs: barrCi).
	b condBr: isB then: bytBlk else: chkWordBlk.

	b positionAtEnd: bytBlk.
	len := self emitSpurLengthFromSlots: ns header64: hdr64 elementKind: #bytes.
	self emitCheckBounds: idx length: len failBlock: fallbackBlk nextBlockName: 'ks_bytp_inb'.
	self emitStoreByteValue: vv valueType: nil to: ra index: idx fallbackBlock: fallbackBlk.
	self finishWithResult: vv surviving: surviving nextBlock: nextBlk.
	^ chkWordBlk
]

{ #category : 'private - kinds' }
LLVMAOTKnownSendEmitter >> emitKnownByteAtPutInDepth: inDepth surviving: surviving rcvrType: rType argTypes: argTypes nextBlock: nextBlk fallbackBlock: fallbackBlk [

	| vv ixv rv idx info |
	vv := self loadStackAt: inDepth.
	ixv := self loadStackAt: inDepth - 1.
	rv := self loadStackAt: inDepth - 2.
	idx := self emitZeroBasedIndexFromSmi: ixv knownType: argTypes first failBlock: fallbackBlk.
	info := self emitResolveByteReceiver: rv knownType: rType fallbackBlock: fallbackBlk.
	self emitCheckMutableHeader32: info second failBlock: fallbackBlk.
	self emitCheckBounds: idx length: info third failBlock: fallbackBlk nextBlockName: 'ks_binb'.
	self
		emitStoreByteValue: vv
		valueType: argTypes second
		to: info first
		index: idx
		fallbackBlock: fallbackBlk.
	self finishWithResult: vv surviving: surviving nextBlock: nextBlk
]

{ #category : 'private - kinds' }
LLVMAOTKnownSendEmitter >> emitKnownBitXorInDepth: inDepth surviving: surviving rcvrType: rType argType: aType nextBlock: nextBlk fallbackBlock: fallbackBlk [

	| b av rv xv res |
	b := self builder.
	av := self loadStackAt: inDepth.
	rv := self loadStackAt: inDepth - 1.
	(rType ~= 'SmallInteger' and: [ aType ~= 'SmallInteger' ])
		ifTrue: [
			| both ok okBlk |
			both := b and: rv and: av.
			ok := b icmp: #ne lhs: (b and: both and: (LLVMValue i64: 1)) rhs: (LLVMValue i64: 0).
			okBlk := self function appendBlock: 'ks_bx_ok'.
			b condBr: ok then: okBlk else: fallbackBlk.
			b positionAtEnd: okBlk ]
		ifFalse: [
			self emitCheckSmi: rv knownType: rType failBlock: fallbackBlk.
			self emitCheckSmi: av knownType: aType failBlock: fallbackBlk ].
	xv := b xor: rv and: av.
	res := b or: xv and: (LLVMValue i64: LLVMAOTFrameModel spurSmiTag).
	self finishWithResult: res surviving: surviving nextBlock: nextBlk
]

{ #category : 'private - helpers' }
LLVMAOTKnownSendEmitter >> isFastMathEnabled [
	"Delegate to the active variant's specialization pass state (`0` = generic body, `1..N` = specialized variant) so per-spec `fastMath: true` never leaks into the generic body or non-fast-math variants."

	| sp |
	sp := lowering ifNotNil: [ lowering specializationPass ].
	^ sp notNil and: [ sp isFastMathEnabled ]
]

{ #category : 'private - kinds' }
LLVMAOTKnownSendEmitter >> emitKnownMinMaxInDepth: inDepth surviving: surviving isMin: isMin rcvrType: rType argType: aType nextBlock: nextBlk fallbackBlock: fallbackBlk [

	| b av rv |
	b := self builder.
	av := self loadStackAt: inDepth.
	rv := self loadStackAt: inDepth - 1.

	(rType = 'SmallInteger' or: [ aType = 'SmallInteger' ]) ifTrue: [
		| res |
		self emitCheckSmi: rv knownType: rType failBlock: fallbackBlk.
		self emitCheckSmi: av knownType: aType failBlock: fallbackBlk.
		res := isMin
			       ifTrue: [ b smin: rv and: av ]
			       ifFalse: [ b smax: rv and: av ].
		^ self finishWithResult: res surviving: surviving nextBlock: nextBlk ].

	(rType = 'SmallFloat64' or: [ aType = 'SmallFloat64' ]) ifTrue: [
		self emitCheckSmallFloat: rv knownType: rType failBlock: fallbackBlk.
		self emitCheckSmallFloat: av knownType: aType failBlock: fallbackBlk.
		^ self
			  emitSmallFloatMinMaxRcvr: rv
			  arg: av
			  isMin: isMin
			  surviving: surviving
			  nextBlock: nextBlk
			  fallbackBlock: fallbackBlk ].

	self
		emitDynamicMinMaxRcvr: rv
		arg: av
		isMin: isMin
		surviving: surviving
		nextBlock: nextBlk
		fallbackBlock: fallbackBlk
]

{ #category : 'private - kinds' }
LLVMAOTKnownSendEmitter >> emitSmallFloatMinMaxRcvr: rv arg: av isMin: isMin surviving: surviving nextBlock: nextBlk fallbackBlock: fallbackBlk [
	"Emit SmallFloat64 `min:` / `max:`. Preserves strict IEEE-754 `fcmp olt`/`ogt + select` by default (exact Pharo NaN and signed-zero semantics); uses `@llvm.minnum.f64` / `@llvm.maxnum.f64` only under `<llvmFastMath>`."

	| b dr da |
	b := self builder.
	dr := LLVMAOTRuntimeABI emitDecodeSmallFloat64On: b value: rv.
	da := LLVMAOTRuntimeABI emitDecodeSmallFloat64On: b value: av.
	self isFastMathEnabled
		ifTrue: [
			| fmm enc |
			fmm := isMin
				       ifTrue: [ b minnumF64: dr and: da ]
				       ifFalse: [ b maxnumF64: dr and: da ].
			enc := LLVMAOTRuntimeABI
				       emitEncodeSmallFloat64On: b
				       function: self function
				       value: fmm
				       zeroOkBranchHint: true
				       failBlock: fallbackBlk.
			self finishWithResult: enc surviving: surviving nextBlock: nextBlk ]
		ifFalse: [
			| fpred fcmp fres |
			fpred := isMin ifTrue: [ #olt ] ifFalse: [ #ogt ].
			fcmp := b fcmp: fpred lhs: dr rhs: da.
			fres := b select: fcmp then: rv else: av.
			self finishWithResult: fres surviving: surviving nextBlock: nextBlk ]
]

{ #category : 'private - kinds' }
LLVMAOTKnownSendEmitter >> emitDynamicMinMaxRcvr: rv arg: av isMin: isMin surviving: surviving nextBlock: nextBlk fallbackBlock: fallbackBlk [

	| b bothSmi smiBlk chkSfBlk sfBlk |
	b := self builder.
	bothSmi := b
		           icmp: #ne
		           lhs: (b and: (b and: rv and: av) and: (LLVMValue i64: 1))
		           rhs: (LLVMValue i64: 0).
	smiBlk := self function appendBlock: 'ks_mm_smi'.
	chkSfBlk := self function appendBlock: 'ks_mm_csf'.
	sfBlk := self function appendBlock: 'ks_mm_sf'.
	b condBr: bothSmi then: smiBlk else: chkSfBlk.

	b positionAtEnd: smiBlk.
	self
		finishWithResult: (isMin
				 ifTrue: [ b smin: rv and: av ]
				 ifFalse: [ b smax: rv and: av ])
		surviving: surviving
		nextBlock: nextBlk.

	b positionAtEnd: chkSfBlk.
	b
		condBr: (b
				 and: (b
						  icmp: #eq
						  lhs: (b and: rv and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
						  rhs: (LLVMValue i64: LLVMAOTFrameModel spurSmallFloatTag))
				 and: (b
						  icmp: #eq
						  lhs: (b and: av and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
						  rhs: (LLVMValue i64: LLVMAOTFrameModel spurSmallFloatTag)))
		then: sfBlk
		else: fallbackBlk.

	b positionAtEnd: sfBlk.
	self
		emitSmallFloatMinMaxRcvr: rv
		arg: av
		isMin: isMin
		surviving: surviving
		nextBlock: nextBlk
		fallbackBlock: fallbackBlk
]

{ #category : 'private - kinds' }
LLVMAOTKnownSendEmitter >> emitKnownBetweenAndInDepth: inDepth surviving: surviving rcvrType: rType argTypes: argTypes nextBlock: nextBlk fallbackBlock: fallbackBlk [

	| b hiv lov rv untyped c1 c2 cond res |
	b := self builder.
	hiv := self loadStackAt: inDepth.
	lov := self loadStackAt: inDepth - 1.
	rv := self loadStackAt: inDepth - 2.

	untyped := OrderedCollection new.
	rType = 'SmallInteger' ifFalse: [ untyped add: rv ].
	argTypes first = 'SmallInteger' ifFalse: [ untyped add: lov ].
	argTypes second = 'SmallInteger' ifFalse: [ untyped add: hiv ].
	untyped isNotEmpty ifTrue: [
		| acc ok okBlk |
		acc := untyped first.
		2 to: untyped size do: [ :idx | acc := b and: acc and: (untyped at: idx) ].
		ok := b icmp: #ne lhs: (b and: acc and: (LLVMValue i64: 1)) rhs: (LLVMValue i64: 0).
		okBlk := self function appendBlock: 'ks_bw_ok'.
		b condBr: ok then: okBlk else: fallbackBlk.
		b positionAtEnd: okBlk ].

	c1 := b icmp: #sge lhs: rv rhs: lov.
	c2 := b icmp: #sle lhs: rv rhs: hiv.
	cond := b and: c1 and: c2.
	res := b select: cond then: self vmTrue else: self vmFalse.
	self finishWithResult: res surviving: surviving nextBlock: nextBlk
]

{ #category : 'private - kinds' }
LLVMAOTKnownSendEmitter >> emitKnownSqrtInDepth: inDepth surviving: surviving rcvrType: rType nextBlock: nextBlk fallbackBlock: fallbackBlk [

	| b rv dx ge0 calcBlk sqv enc |
	rv := self loadStackAt: inDepth.
	self emitCheckSmallFloat: rv knownType: rType failBlock: fallbackBlk.
	b := self builder.
	dx := LLVMAOTRuntimeABI emitDecodeSmallFloat64On: b value: rv.
	ge0 := b fcmp: #oge lhs: dx rhs: (LLVMValue f64: 0.0).
	calcBlk := self function appendBlock: 'ks_sqrt_c'.
	b condBr: ge0 then: calcBlk else: fallbackBlk.

	b positionAtEnd: calcBlk.
	sqv := b sqrtF64: dx.
	enc := LLVMAOTRuntimeABI
		       emitEncodeSmallFloat64On: b
		       function: self function
		       value: sqv
		       zeroOkBranchHint: true
		       failBlock: fallbackBlk.
	self finishWithResult: enc surviving: surviving nextBlock: nextBlk
]

{ #category : 'private - kinds' }
LLVMAOTKnownSendEmitter >> emitKnownSquaredInDepth: inDepth surviving: surviving rcvrType: rType nextBlock: nextBlk fallbackBlock: fallbackBlk [

	| b rv isSmi smiBlk chkSfBlk sfBlk |
	rv := self loadStackAt: inDepth.
	rType = 'SmallInteger' ifTrue: [
		^ self emitKnownSquaredSmi: rv surviving: surviving nextBlock: nextBlk fallbackBlock: fallbackBlk ].
	rType = 'SmallFloat64' ifTrue: [
		^ self emitKnownSquaredSmallFloat: rv surviving: surviving nextBlock: nextBlk fallbackBlock: fallbackBlk ].

	b := self builder.
	isSmi := b icmp: #ne lhs: (b and: rv and: (LLVMValue i64: 1)) rhs: (LLVMValue i64: 0).
	smiBlk := self function appendBlock: 'ks_sq_smi'.
	chkSfBlk := self function appendBlock: 'ks_sq_csf'.
	sfBlk := self function appendBlock: 'ks_sq_sf'.
	b condBr: isSmi then: smiBlk else: chkSfBlk.

	b positionAtEnd: smiBlk.
	self emitKnownSquaredSmi: rv surviving: surviving nextBlock: nextBlk fallbackBlock: fallbackBlk.

	b positionAtEnd: chkSfBlk.
	b
		condBr: (b
				 icmp: #eq
				 lhs: (b and: rv and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
				 rhs: (LLVMValue i64: LLVMAOTFrameModel spurSmallFloatTag))
		then: sfBlk
		else: fallbackBlk.

	b positionAtEnd: sfBlk.
	self emitKnownSquaredSmallFloat: rv surviving: surviving nextBlock: nextBlk fallbackBlock: fallbackBlk
]

{ #category : 'private - kinds' }
LLVMAOTKnownSendEmitter >> emitKnownSquaredSmi: rv surviving: surviving nextBlock: nextBlk fallbackBlock: fallbackBlk [

	| b raw shifted ovPair prod ovBit okBlk res |
	b := self builder.
	raw := b ashr: rv by: (LLVMValue i64: 3).
	shifted := b sub: rv and: (LLVMValue i64: 1).
	ovPair := b smulWithOverflow: raw and: shifted.
	prod := b extractValue: ovPair index: 0.
	ovBit := b extractValue: ovPair index: 1.
	okBlk := self function appendBlock: 'ks_sqi_ok'.
	b condBr: ovBit then: fallbackBlk else: okBlk.

	b positionAtEnd: okBlk.
	res := b or: prod and: (LLVMValue i64: LLVMAOTFrameModel spurSmiTag).
	self finishWithResult: res surviving: surviving nextBlock: nextBlk
]

{ #category : 'private - kinds' }
LLVMAOTKnownSendEmitter >> emitKnownSquaredSmallFloat: rv surviving: surviving nextBlock: nextBlk fallbackBlock: fallbackBlk [

	| b dx prod enc |
	b := self builder.
	dx := LLVMAOTRuntimeABI emitDecodeSmallFloat64On: b value: rv.
	prod := b fmul: dx and: dx.
	enc := LLVMAOTRuntimeABI
		       emitEncodeSmallFloat64On: b
		       function: self function
		       value: prod
		       zeroOkBranchHint: true
		       failBlock: fallbackBlk.
	self finishWithResult: enc surviving: surviving nextBlock: nextBlk
]

{ #category : 'private - kinds' }
LLVMAOTKnownSendEmitter >> emitKnownAsFloatInDepth: inDepth surviving: surviving rcvrType: rType nextBlock: nextBlk fallbackBlock: fallbackBlk [

	| b rv raw dbl enc |
	rv := self loadStackAt: inDepth.
	self emitCheckSmi: rv knownType: rType failBlock: fallbackBlk.
	b := self builder.
	raw := b ashr: rv by: (LLVMValue i64: 3).
	dbl := b sitofp: raw to: LLVMType double.
	enc := LLVMAOTRuntimeABI
		       emitEncodeSmallFloat64On: b
		       function: self function
		       value: dbl
		       zeroOkBranchHint: true
		       failBlock: fallbackBlk.
	self finishWithResult: enc surviving: surviving nextBlock: nextBlk
]
