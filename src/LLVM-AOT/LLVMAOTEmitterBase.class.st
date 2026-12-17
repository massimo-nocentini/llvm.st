"
I am the shared base class for modular SistaV1, Layer A/B known-send, and M4/M5 specialization/vectorization IR emitters operating on an `LLVMAOTSliceLowering` context.

I expose uniform delegating accessors to `lowering`, bailout/back-edge delegation, and `LLVMAOTRuntimeABI` StackPage spill/reload helpers.
"
Class {
	#name : 'LLVMAOTEmitterBase',
	#superclass : 'Object',
	#instVars : [
		'lowering'
	],
	#category : 'LLVM-AOT',
	#package : 'LLVM-AOT'
}

{ #category : 'instance creation' }
LLVMAOTEmitterBase class >> on: aLowering [

	^ self new
		  lowering: aLowering;
		  yourself
]

{ #category : 'delegating' }
LLVMAOTEmitterBase >> bailBlockForPc: curPc depth: curDepth [

	^ lowering bailBlockForPc: curPc depth: curDepth
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> bcStart [

	^ lowering bcStart
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> builder [

	^ lowering builder
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> decoder [

	^ lowering decoder
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> depthVal [

	^ lowering depthVal
]

{ #category : 'delegating' }
LLVMAOTEmitterBase >> emitBackEdgeTo: targetPc depth: curDepth [

	^ lowering emitBackEdgeTo: targetPc depth: curDepth
]

{ #category : 'helpers' }
LLVMAOTEmitterBase >> emitCurIpAtPcOffset: pcByteOffset [

	| curMethod methodPtr |
	curMethod := self loadMethod.
	methodPtr := self builder intToPtr: curMethod type: LLVMType ptr.
	^ self builder gepI8: methodPtr offset: self bcStart + pcByteOffset
]

{ #category : 'helpers' }
LLVMAOTEmitterBase >> emitReloadDepth: reloadDepth [

	LLVMAOTRuntimeABI
		emitReloadOn: self builder
		fp: self fpArg
		spBase: self spBasePtr
		methodSlot: self methodSlot
		rcvrSlot: self rcvrSlot
		tempSlots: self tempSlots
		stackSlots: self stackSlots
		numArgs: self numArgs
		stackDepth: reloadDepth
]

{ #category : 'helpers' }
LLVMAOTEmitterBase >> emitSpillStackDepth: curDepth [

	^ LLVMAOTRuntimeABI
		  emitSpillStackOn: self builder
		  spBase: self spBasePtr
		  stackSlots: self stackSlots
		  depth: curDepth
]

{ #category : 'helpers' }
LLVMAOTEmitterBase >> emitSpillTemps [

	LLVMAOTRuntimeABI
		emitSpillTempsOn: self builder
		fp: self fpArg
		tempSlots: self tempSlots
		numArgs: self numArgs
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> fpArg [

	^ lowering fpArg
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> function [

	^ lowering function
]

{ #category : 'helpers' }
LLVMAOTEmitterBase >> loadMethod [

	^ self builder load: LLVMType i64 from: self methodSlot align: 8
]

{ #category : 'helpers' }
LLVMAOTEmitterBase >> loadReceiver [

	^ self builder load: LLVMType i64 from: self rcvrSlot align: 8
]

{ #category : 'helpers' }
LLVMAOTEmitterBase >> loadStackAt: oneBasedSlotIndex [

	^ self builder
		  load: LLVMType i64
		  from: (self stackSlotAt: oneBasedSlotIndex)
		  align: 8
]

{ #category : 'helpers' }
LLVMAOTEmitterBase >> loadTempAt: zeroBasedTempIndex [

	^ self builder
		  load: LLVMType i64
		  from: (self tempSlotAt: zeroBasedTempIndex)
		  align: 8
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> lowering [

	^ lowering
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> lowering: aLowering [

	lowering := aLowering
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> method [

	^ lowering method
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> methodArg [

	^ lowering methodArg
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> methodSlot [

	^ lowering methodSlot
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> module [

	^ lowering module
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> numArgs [

	^ lowering numArgs
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> numTemps [

	^ lowering numTemps
]

{ #category : 'helpers' }
LLVMAOTEmitterBase >> pcEntryBlockAt: aPc [

	^ self pcEntryBlocks at: aPc
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> pcEntryBlocks [

	^ lowering pcEntryBlocks
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> rcvrSlot [

	^ lowering rcvrSlot
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> spArg [

	^ lowering spArg
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> spBasePtr [

	^ lowering spBasePtr
]

{ #category : 'helpers' }
LLVMAOTEmitterBase >> stackSlotAt: oneBasedSlotIndex [

	^ self stackSlots at: oneBasedSlotIndex
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> stackSlots [

	^ lowering stackSlots
]

{ #category : 'helpers' }
LLVMAOTEmitterBase >> store: aValue toStackAt: oneBasedSlotIndex [

	self builder
		store: aValue
		to: (self stackSlotAt: oneBasedSlotIndex)
		align: 8
]

{ #category : 'helpers' }
LLVMAOTEmitterBase >> store: aValue toTempAt: zeroBasedTempIndex [

	self builder
		store: aValue
		to: (self tempSlotAt: zeroBasedTempIndex)
		align: 8
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> targetLayout [

	^ lowering targetLayout
]

{ #category : 'helpers' }
LLVMAOTEmitterBase >> tempSlotAt: zeroBasedTempIndex [

	^ self tempSlots at: zeroBasedTempIndex + 1
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> tempSlots [

	^ lowering tempSlots
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> vmArg [

	^ lowering vmArg
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> vmFalse [

	^ lowering vmFalse
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> vmLimPtr [

	^ lowering vmLimPtr
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> vmNil [

	^ lowering vmNil
]

{ #category : 'accessing' }
LLVMAOTEmitterBase >> vmTrue [

	^ lowering vmTrue
]
