"
I compile a `LLVMGenericDispatch` 11-slot Spur64 descriptor `Array` (`desc`) into a standalone, GC-safe, epoch-guarded LLVM 23 IR native decision-tree function matching `LLVMIRGenericOrcFn` (ORC ABI v4):

`define i32 @llvm_gd_<id>_e<epoch>(ptr %vm, ptr %sp, i32 %nargs, ptr %out_val, i64 %desc) nounwind`

Return codes:
- `0` : miss / epoch mismatch / forwarder / ambiguous tie -> VM falls back to `llvmir_mm_resolve` or `fallbackMethod` / `101` / `102`;
- `1` : direct native leaf execution — the winning pure-leaf (or quick-primitive) `targetMethod` body ran inline with zero frame push, storing the resulting Spur64 `Oop` in `*out_val`;
- `2` : indexed complex target — stores the winning 1-based `ruleIdx` in `*out_val` so the VM activates `rulesArray[ruleIdx - 1][5]` directly in O(1).

Invariants:
- Pack B Spur64 `!tbaa` (`vm_hot_state`, `stack_frame`, `spur_header`, `spur_payload`) and `!prof` (`2000:1`) branch weights throughout;
- Zero raw moving-GC heap pointers embedded in JIT code (`preorderTable`, `traitTables`, and pointer `VALUE_EQ` literals are loaded dynamically through live `%desc`);
- `switch i64` on packed `tag0 | (tag1 << 32)` for arity 1..2 all-exact rules, followed by a topologically sorted specificity cascade with compile-time overlap/conflict checks preserving exact symmetric Julia ambiguity semantics.
"
Class {
	#name : 'LLVMGenericDecisionTreeCompiler',
	#superclass : 'Object',
	#instVars : [
		'descriptor',
		'symbolName',
		'aotEpoch',
		'targetLayout',
		'module',
		'function',
		'builder',
		'vmArg',
		'spArg',
		'nargsArg',
		'outValArg',
		'descArg',
		'descPtrVal',
		'vmNilVal',
		'vmTrueVal',
		'vmFalseVal',
		'missBlock',
		'argOops',
		'argTags',
		'argPreorders',
		'traitTablesPtrVal',
		'arity',
		'expectedNargs',
		'policySymbol',
		'rulesArray'
	],
	#category : 'LLVM-Orc',
	#package : 'LLVM-Orc'
}

{ #category : 'compiling' }
LLVMGenericDecisionTreeCompiler class >> compileDescriptor: aDescriptorArray symbolName: aSymbolName aotEpoch: anAotEpochInteger layout: aTargetLayout [

	^ self new
		  descriptor: aDescriptorArray;
		  symbolName: aSymbolName;
		  aotEpoch: anAotEpochInteger;
		  targetLayout: aTargetLayout;
		  buildIR
]

{ #category : 'accessing' }
LLVMGenericDecisionTreeCompiler >> aotEpoch [

	^ aotEpoch ifNil: [ 1 ]
]

{ #category : 'accessing' }
LLVMGenericDecisionTreeCompiler >> aotEpoch: anInteger [

	aotEpoch := anInteger
]

{ #category : 'compiling' }
LLVMGenericDecisionTreeCompiler >> buildIR [

	| descEpoch dispId sym entryBlk nargsOkBlk tagsStartBlk indexedEntries orderedEntries partitioned switchEntries cascadeEntries cascadeStartBlk |
	(LLVMGenericDispatch isValidDescriptor: descriptor) ifFalse: [
		LLVMGenericDispatchError signal: 'Invalid generic dispatch descriptor for IR compilation' ].

	arity := descriptor at: 2.
	expectedNargs := arity - 1.
	policySymbol := ((descriptor at: 3) bitAnd: 1) ~= 0
		                ifTrue: [ #clos ]
		                ifFalse: [ #symmetric ].
	descEpoch := descriptor at: 4.
	rulesArray := descriptor at: 5.
	dispId := descriptor at: 11.
	sym := symbolName ifNil: [
		       'llvm_gd_' , dispId asString , '_e' , descEpoch asString ].

	module := LLVMModule named: sym.
	self targetLayout targetDataLayout ifNotNil: [ :dl | module targetDataLayout: dl ].
	self targetLayout targetTriple ifNotNil: [ :tr | module targetTriple: tr ].
	module ensureSpur64TbaaTree.

	function := module
		            defineFunction: sym
		            returnType: LLVMType i32
		            paramTypes: {
				            LLVMType ptr.
				            LLVMType ptr.
				            LLVMType i32.
				            LLVMType ptr.
				            LLVMType i64 }
		            paramNames: #( 'vm' 'sp' 'nargs' 'out_val' 'desc' )
		            attributes: 'nounwind'.
	vmArg := function argumentAt: 1.
	spArg := function argumentAt: 2.
	nargsArg := function argumentAt: 3.
	outValArg := function argumentAt: 4.
	descArg := function argumentAt: 5.

	builder := LLVMIRBuilder new
		           address32: self targetLayout address32;
		           yourself.

	entryBlk := function appendBlock: 'entry'.
	nargsOkBlk := function appendBlock: 'nargs_ok'.
	tagsStartBlk := function appendBlock: 'tags_start'.
	missBlock := function appendBlock: 'miss'.

	"1. Guard nargs == expectedNargs"
	builder positionAtEnd: entryBlk.
	builder
		condBrLikely: (builder icmp: #eq lhs: nargsArg rhs: (LLVMValue i32: expectedNargs))
		trueBlock: nargsOkBlk
		falseBlock: missBlock.

	"2. Guard %desc 11-slot Array header, desc[0] == magic, desc[10] == dispatcherId, and desc[3] == descEpoch (!tbaa !spur_payload, !prof !2000:1)"
	builder positionAtEnd: nargsOkBlk.
	self
		emitDescriptorGuardEpoch: descEpoch
		dispatcherId: dispId
		then: tagsStartBlk.

	"If zero rules exist, jump straight to missBlock (ret 0 -> fallbackMethod or 101)"
	builder positionAtEnd: tagsStartBlk.
	rulesArray isEmpty ifTrue: [
		builder br: missBlock.
		builder positionAtEnd: missBlock.
		builder ret: (LLVMValue i32: 0).
		^ module printIR ].

	"3. Load VM singletons (nil, true, false), stack arguments (sp + (nargs - pos)*8), and extract 22-bit Spur64 class tags"
	self emitLoadVmSingletons.
	self emitExtractArgumentsAndClassTags.

	"4. Topologically order rules and compute compile-time conflictPeers for exact symmetric ambiguity preservation"
	indexedEntries := (1 to: rulesArray size) collect: [ :idx |
		                  Dictionary new
			                  at: #ruleIdx put: idx;
			                  at: #rule put: (rulesArray at: idx);
			                  yourself ].
	orderedEntries := self topologicallyOrderRuleEntries: indexedEntries.
	self populateConflictPeersForOrderedEntries: orderedEntries.

	"5. Partition arity 1..2 exact-key groups into O(1) switch i64 ONLY when the entire group has zero conflict peers (in either direction) and strictly dominates every overlapping cascade rule"
	partitioned := self partitionSwitchAndCascadeEntriesFrom: orderedEntries.
	switchEntries := partitioned first.
	cascadeEntries := partitioned second.

	cascadeStartBlk := cascadeEntries isEmpty
		                   ifTrue: [ missBlock ]
		                   ifFalse: [ function appendBlock: 'cascade_entry' ].

	switchEntries isNotEmpty
		ifTrue: [
			self
				emitExactSwitchStageFor: switchEntries
				defaultBlock: cascadeStartBlk ]
		ifFalse: [ builder br: cascadeStartBlk ].

	cascadeEntries isNotEmpty ifTrue: [
		builder positionAtEnd: cascadeStartBlk.
		"6. Preload live preorderTable (desc[5]) and traitTables (desc[6]) only on the cascade path so unmapped classes never penalize or abort exact-switch hits"
		self emitPreloadPreorderValuesIfNeededFor: cascadeEntries.
		self emitPreloadTraitTablesPtrIfNeededFor: cascadeEntries.
		self emitGeneralCascadeStageFor: cascadeEntries ].

	builder positionAtEnd: missBlock.
	builder ret: (LLVMValue i32: 0).
	^ module printIR
]

{ #category : 'accessing' }
LLVMGenericDecisionTreeCompiler >> descriptor [

	^ descriptor
]

{ #category : 'accessing' }
LLVMGenericDecisionTreeCompiler >> descriptor: aDescriptorArray [

	descriptor := aDescriptorArray
]

{ #category : 'private - guards' }
LLVMGenericDecisionTreeCompiler >> emitDescriptorGuardEpoch: descEpochInteger dispatcherId: dispIdInteger then: nextBlk [
	"Validate %desc is a non-forwarded 11-slot Spur64 pointer object with desc[0] == magic, desc[10] == dispatcherId, and desc[3] == descEpoch."

	| isPtr ptrBlk shapeBlk magicBlk idBlk epChkBlk hdr64 hdr32 notFwd shapeBits shapeOk taggedMagic liveMagic taggedId liveId taggedEp liveEp |
	isPtr := builder
		         icmp: #eq
		         lhs: (builder and: descArg and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
		         rhs: (LLVMValue i64: 0).
	ptrBlk := function appendBlock: 'desc_ptr'.
	shapeBlk := function appendBlock: 'desc_shape'.
	magicBlk := function appendBlock: 'desc_magic'.
	idBlk := function appendBlock: 'desc_id'.
	epChkBlk := function appendBlock: 'desc_ep'.
	builder condBrLikely: isPtr trueBlock: ptrBlk falseBlock: missBlock.

	builder positionAtEnd: ptrBlk.
	descPtrVal := builder intToPtr: descArg type: LLVMType ptr.
	hdr64 := builder
		         load: LLVMType i64
		         from: descPtrVal
		         align: 8
		         tbaa: module tbaaSpurHeaderId.
	hdr32 := builder trunc: hdr64 to: LLVMType i32.
	notFwd := builder
		          icmp: #ne
		          lhs: (builder and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask))
		          rhs: (LLVMValue i32: 0).
	builder condBrLikely: notFwd trueBlock: shapeBlk falseBlock: missBlock.

	"Verify format == 2 (bits 24..28) and raw numSlots == 11 (bits 56..63)"
	builder positionAtEnd: shapeBlk.
	shapeBits := builder
		             and: (builder lshr: hdr64 by: (LLVMValue i64: 24))
		             and: (LLVMValue i64: 16rFF0000001F).
	shapeOk := builder icmp: #eq lhs: shapeBits rhs: (LLVMValue i64: 16r0B00000002).
	builder condBrLikely: shapeOk trueBlock: magicBlk falseBlock: missBlock.

	builder positionAtEnd: magicBlk.
	taggedMagic := (LLVMGenericDispatch descriptorMagic bitShift: 3)
	               bitOr: LLVMAOTFrameModel spurSmiTag.
	liveMagic := builder
		             load: LLVMType i64
		             from: (builder gepI8: descPtrVal offset: 8)
		             align: 8
		             tbaa: module tbaaSpurPayloadId.
	builder
		condBrLikely: (builder icmp: #eq lhs: liveMagic rhs: (LLVMValue i64: taggedMagic))
		trueBlock: idBlk
		falseBlock: missBlock.

	builder positionAtEnd: idBlk.
	taggedId := (dispIdInteger bitShift: 3) bitOr: LLVMAOTFrameModel spurSmiTag.
	liveId := builder
		          load: LLVMType i64
		          from: (builder gepI8: descPtrVal offset: 88)
		          align: 8
		          tbaa: module tbaaSpurPayloadId.
	builder
		condBrLikely: (builder icmp: #eq lhs: liveId rhs: (LLVMValue i64: taggedId))
		trueBlock: epChkBlk
		falseBlock: missBlock.

	builder positionAtEnd: epChkBlk.
	taggedEp := (descEpochInteger bitShift: 3) bitOr: LLVMAOTFrameModel spurSmiTag.
	liveEp := builder
		          load: LLVMType i64
		          from: (builder gepI8: descPtrVal offset: 32)
		          align: 8
		          tbaa: module tbaaSpurPayloadId.
	builder
		condBrLikely: (builder icmp: #eq lhs: liveEp rhs: (LLVMValue i64: taggedEp))
		trueBlock: nextBlk
		falseBlock: missBlock
]

{ #category : 'private - lowering' }
LLVMGenericDecisionTreeCompiler >> emitExactSwitchBucket: bucketEntries groupIndex: gIdx fallbackBlock: fallbackBlk [
	"Every bucket entering the exact switch has zero conflict peers in either direction and strictly descending specificity weights, so the first matching entry in topological order is unconditionally the unique maximal winner."

	bucketEntries withIndexDo: [ :entry :idx |
		| rule ruleIdx predSpec nextTryBlk matchBlk |
		rule := entry at: #rule.
		ruleIdx := entry at: #ruleIdx.
		predSpec := rule at: 5.
		nextTryBlk := idx < bucketEntries size
			              ifTrue: [ function appendBlock: 'sw_' , gIdx asString , '_n' , idx asString ]
			              ifFalse: [ fallbackBlk ].
		matchBlk := function appendBlock: 'sw_hit_r' , ruleIdx asString.

		predSpec
			ifNil: [ builder br: matchBlk ]
			ifNotNil: [
				self
					emitPredicateSpec: predSpec
					ruleIndex: ruleIdx
					path: #(  )
					labelPrefix: 'swp_r' , ruleIdx asString
					thenBlock: matchBlk
					failBlock: nextTryBlk ].

		builder positionAtEnd: matchBlk.
		self emitRuleWinningAction: entry.

		idx < bucketEntries size ifTrue: [ builder positionAtEnd: nextTryBlk ] ]
]

{ #category : 'private - predicates' }
LLVMGenericDecisionTreeCompiler >> emitByteSizePredicateKind: kind threshold: thresholdInt oop: argOop labelPrefix: pfx thenBlock: thenBlk failBlock: failBlk [

	| objPtr hdr64 fmt isBytes bytesBlk ns byteLen cmp |
	objPtr := self emitGuardHeapObject: argOop labelPrefix: pfx failBlock: failBlk.
	hdr64 := builder
		         load: LLVMType i64
		         from: objPtr
		         align: 8
		         tbaa: module tbaaSpurHeaderId.
	fmt := builder
		       and: (builder lshr: hdr64 by: (LLVMValue i64: LLVMAOTFrameModel spurFormatShift))
		       and: (LLVMValue i64: LLVMAOTFrameModel spurFormatMask).
	isBytes := builder
		           icmp: #ule
		           lhs: (builder sub: fmt and: (LLVMValue i64: 16))
		           rhs: (LLVMValue i64: 7).
	bytesBlk := function appendBlock: pfx , '_b'.
	builder condBr: isBytes then: bytesBlk else: failBlk.

	builder positionAtEnd: bytesBlk.
	ns := LLVMAOTRuntimeABI
		      emitSpurNumSlotsOn: builder
		      function: function
		      objectPtr: objPtr
		      header64: hdr64.
	byteLen := builder
		           sub: (builder shl: ns by: (LLVMValue i64: 3))
		           and: (builder and: fmt and: (LLVMValue i64: 7)).
	cmp := kind = 1
		       ifTrue: [ builder icmp: #uge lhs: byteLen rhs: (LLVMValue i64: thresholdInt) ]
		       ifFalse: [ builder icmp: #ult lhs: byteLen rhs: (LLVMValue i64: thresholdInt) ].
	builder condBr: cmp then: thenBlk else: failBlk
]

{ #category : 'private - lowering' }
LLVMGenericDecisionTreeCompiler >> emitExactSwitchStageFor: switchEntries defaultBlock: defaultBlk [

	| keyVal groups orderedKeys cases switchBlk |
	keyVal := arity = 1
		          ifTrue: [ argTags at: 1 ]
		          ifFalse: [
			          builder
				          or: (argTags at: 1)
				          and: (builder shl: (argTags at: 2) by: (LLVMValue i64: 32)) ].
	switchBlk := builder currentBlock.

	groups := Dictionary new.
	orderedKeys := OrderedCollection new.
	switchEntries do: [ :entry |
		| key bucket |
		key := self packedExactKeyForRule: (entry at: #rule).
		bucket := groups at: key ifAbsentPut: [
			          orderedKeys add: key.
			          OrderedCollection new ].
		bucket add: entry ].

	cases := orderedKeys withIndexCollect: [ :key :gIdx |
		         | bucket caseEntryBlk |
		         bucket := groups at: key.
		         caseEntryBlk := function appendBlock: 'sw_case_' , gIdx asString.
		         builder positionAtEnd: caseEntryBlk.
		         self emitExactSwitchBucket: bucket groupIndex: gIdx fallbackBlock: defaultBlk.
		         key -> caseEntryBlk ].

	builder positionAtEnd: switchBlk.
	builder switch: keyVal default: defaultBlk cases: cases
]

{ #category : 'private - predicates' }
LLVMGenericDecisionTreeCompiler >> emitExpectedOopForValueEq: expectedObj ruleIndex: ruleIdx path: subIndexPath labelPrefix: pfx [
	"Return an i64 LLVMValue for VALUE_EQ with ZERO embedded moving-GC heap pointers."

	| immOop tbaaPay rulesOop rulesPtr ruleOop rulePtr predOop curPtr |
	expectedObj == nil ifTrue: [ ^ vmNilVal ].
	expectedObj == true ifTrue: [ ^ vmTrueVal ].
	expectedObj == false ifTrue: [ ^ vmFalseVal ].
	immOop := LLVMAOTRuntimeABI immediateOopFor: expectedObj.
	immOop ifNotNil: [
		^ LLVMValue i64: (LLVMAOTSpeculativeInliner signedI64ForUnsignedOop: immOop) ].

	"Heap literal (e.g. Symbol): load dynamically from live %desc -> rulesArray -> rule -> predSpec!"
	tbaaPay := module tbaaSpurPayloadId.
	rulesOop := builder
		            load: LLVMType i64
		            from: (builder gepI8: descPtrVal offset: 40)
		            align: 8
		            tbaa: tbaaPay.
	rulesPtr := self emitGuardHeapObject: rulesOop labelPrefix: pfx , '_rs' failBlock: missBlock.
	ruleOop := builder
		           load: LLVMType i64
		           from: (builder gepI8: rulesPtr offset: 8 + ((ruleIdx - 1) * 8))
		           align: 8
		           tbaa: tbaaPay.
	rulePtr := self emitGuardHeapObject: ruleOop labelPrefix: pfx , '_rl' failBlock: missBlock.
	predOop := builder
		           load: LLVMType i64
		           from: (builder gepI8: rulePtr offset: 40)
		           align: 8
		           tbaa: tbaaPay.
	curPtr := self emitGuardHeapObject: predOop labelPrefix: pfx , '_pr' failBlock: missBlock.
	subIndexPath withIndexDo: [ :subIdx :depthIdx |
		| subsOop subsPtr childOop |
		subsOop := builder
			           load: LLVMType i64
			           from: (builder gepI8: curPtr offset: 16)
			           align: 8
			           tbaa: tbaaPay.
		subsPtr := self
			           emitGuardHeapObject: subsOop
			           labelPrefix: pfx , '_sb' , depthIdx asString
			           failBlock: missBlock.
		childOop := builder
			            load: LLVMType i64
			            from: (builder gepI8: subsPtr offset: 8 + ((subIdx - 1) * 8))
			            align: 8
			            tbaa: tbaaPay.
		curPtr := self
			          emitGuardHeapObject: childOop
			          labelPrefix: pfx , '_ch' , depthIdx asString
			          failBlock: missBlock ].
	^ builder
		  load: LLVMType i64
		  from: (builder gepI8: curPtr offset: 24)
		  align: 8
		  tbaa: tbaaPay
]

{ #category : 'private - tags' }
LLVMGenericDecisionTreeCompiler >> emitExtractArgumentsAndClassTags [

	argOops := Array new: arity.
	argTags := Array new: arity.
	0 to: arity - 1 do: [ :pos |
		| byteOff slotPtr oopVal tagVal |
		byteOff := (expectedNargs - pos) * 8.
		slotPtr := builder gepI8: spArg offset: byteOff.
		oopVal := builder
			          load: LLVMType i64
			          from: slotPtr
			          align: 8
			          tbaa: module tbaaStackFrameId.
		tagVal := self emitExtractClassTagForOop: oopVal position: pos.
		argOops at: pos + 1 put: oopVal.
		argTags at: pos + 1 put: tagVal ]
]

{ #category : 'private - tags' }
LLVMGenericDecisionTreeCompiler >> emitExtractClassTagForOop: oopVal position: pos [

	| immBlk curBlk lowTag isPtr ptrBlk ptrOkBlk joinBlk objPtr hdr32 notFwd ci64 |
	curBlk := builder currentBlock.
	lowTag := builder and: oopVal and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask).
	isPtr := builder icmp: #eq lhs: lowTag rhs: (LLVMValue i64: 0).
	ptrBlk := function appendBlock: 'arg' , pos asString , '_ptr'.
	ptrOkBlk := function appendBlock: 'arg' , pos asString , '_ptrok'.
	joinBlk := function appendBlock: 'arg' , pos asString , '_tag'.
	immBlk := curBlk.
	builder condBr: isPtr then: ptrBlk else: joinBlk.

	builder positionAtEnd: ptrBlk.
	objPtr := builder intToPtr: oopVal type: LLVMType ptr.
	hdr32 := builder
		         load: LLVMType i32
		         from: objPtr
		         align: 4
		         tbaa: module tbaaSpurHeaderId.
	notFwd := builder
		          icmp: #ne
		          lhs: (builder and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask))
		          rhs: (LLVMValue i32: 0).
	builder condBrLikely: notFwd trueBlock: ptrOkBlk falseBlock: missBlock.

	builder positionAtEnd: ptrOkBlk.
	ci64 := builder
		        zext: (builder and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask))
		        to: LLVMType i64.
	builder br: joinBlk.

	builder positionAtEnd: joinBlk.
	^ builder
		  phi: LLVMType i64
		  incoming: {
				  lowTag -> immBlk.
				  ci64 -> ptrOkBlk }
]

{ #category : 'private - lowering' }
LLVMGenericDecisionTreeCompiler >> emitGeneralCascadeStageFor: cascadeEntries [

	cascadeEntries withIndexDo: [ :entry :idx |
		| ruleIdx conflicts nextRuleBlk matchedBlk winBlk |
		ruleIdx := entry at: #ruleIdx.
		conflicts := entry at: #conflictPeers.
		nextRuleBlk := idx < cascadeEntries size
			               ifTrue: [ function appendBlock: 'casc_next_' , idx asString ]
			               ifFalse: [ missBlock ].
		matchedBlk := function appendBlock: 'casc_hit_r' , ruleIdx asString.

		self
			emitRuleConditionCheckFor: entry
			labelPrefix: 'r' , ruleIdx asString
			thenBlock: matchedBlk
			failBlock: nextRuleBlk.

		builder positionAtEnd: matchedBlk.
		conflicts isEmpty
			ifTrue: [ self emitRuleWinningAction: entry ]
			ifFalse: [
				winBlk := function appendBlock: 'casc_win_r' , ruleIdx asString.
				self
					emitNoMatchingConflictPeers: conflicts
					forRuleIndex: ruleIdx
					thenBlock: winBlk.
				builder positionAtEnd: winBlk.
				self emitRuleWinningAction: entry ].

		idx < cascadeEntries size ifTrue: [ builder positionAtEnd: nextRuleBlk ] ]
]

{ #category : 'private - guards' }
LLVMGenericDecisionTreeCompiler >> emitGuardHeapObject: oopVal labelPrefix: pfx failBlock: failBlk [
	"Verify oopVal is a non-forwarded Spur64 heap pointer and return its `ptr` LLVMValue."

	| isPtr ptrBlk okBlk ptr hdr32 notFwd |
	isPtr := builder
		         icmp: #eq
		         lhs: (builder and: oopVal and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
		         rhs: (LLVMValue i64: 0).
	ptrBlk := function appendBlock: pfx , '_hp'.
	okBlk := function appendBlock: pfx , '_hpok'.
	builder condBrLikely: isPtr trueBlock: ptrBlk falseBlock: failBlk.

	builder positionAtEnd: ptrBlk.
	ptr := builder intToPtr: oopVal type: LLVMType ptr.
	hdr32 := builder
		         load: LLVMType i32
		         from: ptr
		         align: 4
		         tbaa: module tbaaSpurHeaderId.
	notFwd := builder
		          icmp: #ne
		          lhs: (builder and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask))
		          rhs: (LLVMValue i32: 0).
	builder condBrLikely: notFwd trueBlock: okBlk falseBlock: missBlock.

	builder positionAtEnd: okBlk.
	^ ptr
]

{ #category : 'private - tags' }
LLVMGenericDecisionTreeCompiler >> emitLoadVmSingletons [

	| layout tbaaVm |
	layout := self targetLayout.
	tbaaVm := module tbaaVmHotStateId.
	vmNilVal := builder
		            load: LLVMType i64
		            from: (builder gepI8: vmArg offset: layout offNilObj)
		            align: 8
		            tbaa: tbaaVm.
	vmTrueVal := builder
		             load: LLVMType i64
		             from: (builder gepI8: vmArg offset: layout offTrueObj)
		             align: 8
		             tbaa: tbaaVm.
	vmFalseVal := builder
		              load: LLVMType i64
		              from: (builder gepI8: vmArg offset: layout offFalseObj)
		              align: 8
		              tbaa: tbaaVm
]

{ #category : 'private - lowering' }
LLVMGenericDecisionTreeCompiler >> emitNoMatchingConflictPeers: conflictEntries forRuleIndex: ruleIdx thenBlock: winBlk [
	"Verify none of conflictEntries also match the current runtime arguments. If any conflict peer matches, branch to missBlock (ret 0 -> VM signals AMBIGUOUS 102)."

	conflictEntries withIndexDo: [ :peerEntry :cIdx |
		| peerNextBlk |
		peerNextBlk := cIdx < conflictEntries size
			               ifTrue: [
				               function appendBlock:
					               'amb_r' , ruleIdx asString , '_c' , cIdx asString ]
			               ifFalse: [ winBlk ].
		self
			emitRuleConditionCheckFor: peerEntry
			labelPrefix: 'amb_r' , ruleIdx asString , '_p' , cIdx asString
			thenBlock: missBlock
			failBlock: peerNextBlk.
		cIdx < conflictEntries size ifTrue: [ builder positionAtEnd: peerNextBlk ] ]
]

{ #category : 'private - predicates' }
LLVMGenericDecisionTreeCompiler >> emitPredicateSpec: predSpec ruleIndex: ruleIdx path: subIndexPath labelPrefix: pfx thenBlock: thenBlk failBlock: failBlk [

	| kind pos argOop |
	kind := predSpec at: 1.
	kind = 8 ifTrue: [
		| subs |
		subs := predSpec at: 2.
		subs withIndexDo: [ :sub :sIdx |
			| nextSubBlk |
			nextSubBlk := sIdx < subs size
				              ifTrue: [ function appendBlock: pfx , '_a' , sIdx asString ]
				              ifFalse: [ thenBlk ].
			self
				emitPredicateSpec: sub
				ruleIndex: ruleIdx
				path: (subIndexPath copyWith: sIdx)
				labelPrefix: pfx , '_s' , sIdx asString
				thenBlock: nextSubBlk
				failBlock: failBlk.
			sIdx < subs size ifTrue: [ builder positionAtEnd: nextSubBlk ] ].
		^ self ].

	pos := predSpec at: 2.
	argOop := argOops at: pos + 1.

	(kind = 1 or: [ kind = 2 ]) ifTrue: [
		^ self
			  emitByteSizePredicateKind: kind
			  threshold: (predSpec at: 3)
			  oop: argOop
			  labelPrefix: pfx
			  thenBlock: thenBlk
			  failBlock: failBlk ].

	(kind = 3 or: [ kind = 4 or: [ kind = 7 ] ]) ifTrue: [
		^ self
			  emitSlotOrNonEmptyPredicateKind: kind
			  threshold: (kind = 7 ifTrue: [ 1 ] ifFalse: [ predSpec at: 3 ])
			  oop: argOop
			  labelPrefix: pfx
			  thenBlock: thenBlk
			  failBlock: failBlk ].

	kind = 5 ifTrue: [
		| isSmi smiBlk raw geLo leHi |
		isSmi := builder
			         icmp: #eq
			         lhs: (builder and: argOop and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
			         rhs: (LLVMValue i64: LLVMAOTFrameModel spurSmiTag).
		smiBlk := function appendBlock: pfx , '_smi'.
		builder condBr: isSmi then: smiBlk else: failBlk.
		builder positionAtEnd: smiBlk.
		raw := builder ashr: argOop by: (LLVMValue i64: 3).
		geLo := builder icmp: #sge lhs: raw rhs: (LLVMValue i64: (predSpec at: 3)).
		leHi := builder icmp: #sle lhs: raw rhs: (LLVMValue i64: (predSpec at: 4)).
		^ builder
			  condBr: (builder and: geLo and: leHi)
			  then: thenBlk
			  else: failBlk ].

	kind = 6 ifTrue: [
		| expected expectedVal |
		expected := predSpec at: 3.
		expectedVal := self
			               emitExpectedOopForValueEq: expected
			               ruleIndex: ruleIdx
			               path: subIndexPath
			               labelPrefix: pfx.
		^ builder
			  condBr: (builder icmp: #eq lhs: argOop rhs: expectedVal)
			  then: thenBlk
			  else: failBlk ].

	builder br: missBlock
]

{ #category : 'private - tables' }
LLVMGenericDecisionTreeCompiler >> emitPreloadPreorderValuesIfNeededFor: targetEntries [
	"Preload `preorderTable[tag]` as an i32 (0 when unmapped or out-of-bounds) for every position referenced by a subclass (kind = 2) or trait (kind = 3) rule in `targetEntries`, without aborting rules that do not inspect that position."

	| neededPositions preTblOop preTblPtr preHdr64 preSlots preOdd preLen |
	argPreorders := Array new: arity.
	neededPositions := OrderedCollection new.
	1 to: arity do: [ :p |
		(targetEntries anySatisfy: [ :e |
			 | k |
			 k := ((e at: #rule) at: 2) at: p.
			 k = 2 or: [ k = 3 ] ]) ifTrue: [ neededPositions add: p ] ].
	neededPositions isEmpty ifTrue: [ ^ self ].

	preTblOop := builder
		             load: LLVMType i64
		             from: (builder gepI8: descPtrVal offset: 48)
		             align: 8
		             tbaa: module tbaaSpurPayloadId.
	preTblPtr := self emitGuardHeapObject: preTblOop labelPrefix: 'pretbl' failBlock: missBlock.
	preHdr64 := builder
		            load: LLVMType i64
		            from: preTblPtr
		            align: 8
		            tbaa: module tbaaSpurHeaderId.
	preSlots := LLVMAOTRuntimeABI
		            emitSpurNumSlotsOn: builder
		            function: function
		            objectPtr: preTblPtr
		            header64: preHdr64.
	preOdd := builder
		          and: (builder lshr: preHdr64 by: (LLVMValue i64: LLVMAOTFrameModel spurFormatShift))
		          and: (LLVMValue i64: 1).
	preLen := builder sub: (builder shl: preSlots by: (LLVMValue i64: 1)) and: preOdd.

	neededPositions do: [ :p |
		| curBlk tag inBnd loadBlk joinBlk elemOff preVal |
		curBlk := builder currentBlock.
		tag := argTags at: p.
		inBnd := builder icmp: #ult lhs: tag rhs: preLen.
		loadBlk := function appendBlock: 'pre_ld_' , p asString.
		joinBlk := function appendBlock: 'pre_jn_' , p asString.
		builder condBrLikely: inBnd trueBlock: loadBlk falseBlock: joinBlk.

		builder positionAtEnd: loadBlk.
		elemOff := builder
			           add: (LLVMValue i64: 8)
			           and: (builder shl: tag by: (LLVMValue i64: 2)).
		preVal := builder
			          load: LLVMType i32
			          from: (builder gepI8: preTblPtr offset: elemOff)
			          align: 4
			          tbaa: module tbaaSpurPayloadId.
		builder br: joinBlk.

		builder positionAtEnd: joinBlk.
		argPreorders
			at: p
			put: (builder
					 phi: LLVMType i32
					 incoming: {
							 (LLVMValue i32: 0) -> curBlk.
							 preVal -> loadBlk }) ]
]

{ #category : 'private - tables' }
LLVMGenericDecisionTreeCompiler >> emitPreloadTraitTablesPtrIfNeededFor: orderedEntries [

	| usesTrait traitTblsOop |
	usesTrait := orderedEntries anySatisfy: [ :e |
		             | kinds |
		             kinds := (e at: #rule) at: 2.
		             (1 to: arity) anySatisfy: [ :p | (kinds at: p) = 3 ] ].
	usesTrait ifFalse: [ ^ self ].
	traitTblsOop := builder
		                load: LLVMType i64
		                from: (builder gepI8: descPtrVal offset: 56)
		                align: 8
		                tbaa: module tbaaSpurPayloadId.
	traitTablesPtrVal := self
		                     emitGuardHeapObject: traitTblsOop
		                     labelPrefix: 'trtbls'
		                     failBlock: missBlock
]

{ #category : 'private - leaf execution' }
LLVMGenericDecisionTreeCompiler >> emitQuickPrimInlineResult: primIdx rcvr: rcvrVal [

	| ivarIdx rPtr ivarPtr |
	primIdx = 256 ifTrue: [ ^ rcvrVal ].
	primIdx = 257 ifTrue: [ ^ vmTrueVal ].
	primIdx = 258 ifTrue: [ ^ vmFalseVal ].
	primIdx = 259 ifTrue: [ ^ vmNilVal ].
	primIdx = 260 ifTrue: [ ^ LLVMValue i64: -7 ].
	primIdx = 261 ifTrue: [ ^ LLVMValue i64: 1 ].
	primIdx = 262 ifTrue: [ ^ LLVMValue i64: 9 ].
	primIdx = 263 ifTrue: [ ^ LLVMValue i64: 17 ].
	ivarIdx := primIdx - 264.
	rPtr := builder intToPtr: rcvrVal type: LLVMType ptr.
	ivarPtr := builder gepI8: rPtr offset: (LLVMAOTFrameModel ivarByteOffset: ivarIdx).
	^ builder
		  load: LLVMType i64
		  from: ivarPtr
		  align: 8
		  tbaa: module tbaaSpurPayloadId
]

{ #category : 'private - lowering' }
LLVMGenericDecisionTreeCompiler >> emitRuleConditionCheckFor: entry labelPrefix: pfx thenBlock: thenBlk failBlock: failBlk [

	| rule ruleIdx kinds starts spans predSpec steps |
	rule := entry at: #rule.
	ruleIdx := entry at: #ruleIdx.
	kinds := rule at: 2.
	starts := rule at: 3.
	spans := rule at: 4.
	predSpec := rule at: 5.

	steps := OrderedCollection new.
	1 to: arity do: [ :p |
		| k |
		k := kinds at: p.
		k ~= 0 ifTrue: [ steps add: { #pos. p. k. (starts at: p). (spans at: p) } ] ].
	predSpec ifNotNil: [ steps add: { #pred. predSpec } ].

	steps isEmpty ifTrue: [
		builder br: thenBlk.
		^ self ].

	steps withIndexDo: [ :step :sIdx |
		| nextStepBlk |
		nextStepBlk := sIdx < steps size
			               ifTrue: [ function appendBlock: pfx , '_s' , sIdx asString ]
			               ifFalse: [ thenBlk ].
		step first == #pos
			ifTrue: [
				self
					emitSinglePositionGuardPosition: step second
					kind: step third
					start: step fourth
					span: step fifth
					labelPrefix: pfx , '_p' , step second asString
					thenBlock: nextStepBlk
					failBlock: failBlk ]
			ifFalse: [
				self
					emitPredicateSpec: step second
					ruleIndex: ruleIdx
					path: #(  )
					labelPrefix: pfx , '_pr'
					thenBlock: nextStepBlk
					failBlock: failBlk ].
		sIdx < steps size ifTrue: [ builder positionAtEnd: nextStepBlk ] ]
]

{ #category : 'private - leaf execution' }
LLVMGenericDecisionTreeCompiler >> emitRuleWinningAction: entry [
	"When targetMethod has a concrete exact or leaf receiver class and passes pure-leaf (or quick-prim) eligibility, emit its body inline into the matching arm, store Oop into *out_val, and return i32 1; otherwise store 1-based ruleIdx into *out_val and return i32 2."

	| rule ruleIdx targetMethod rcvrClassIdx primIdx |
	rule := entry at: #rule.
	ruleIdx := entry at: #ruleIdx.
	targetMethod := rule at: 6.
	rcvrClassIdx := self inlineableReceiverClassIdxForRule: rule.

	(rcvrClassIdx notNil and: [
		 expectedNargs = 0 and: [
			 targetMethod numArgs = 0 and: [
				 primIdx := targetMethod primitive.
				 (primIdx between: 256 and: 519) and: [
					 (rcvrClassIdx = LLVMAOTFrameModel spurClassContextIndex and: [
						  primIdx between: 264 and: 266 ]) not and: [
						 primIdx < 264 or: [ rcvrClassIdx > 7 ] ] ] ] ] ]) ifTrue: [
		| quickRes |
		quickRes := self emitQuickPrimInlineResult: primIdx rcvr: (argOops at: 1).
		builder store: quickRes to: outValArg align: 8.
		builder ret: (LLVMValue i32: 1).
		^ self ].

	(rcvrClassIdx notNil and: [
		 LLVMAOTSpeculativeInliner
			 isEligibleForSpeculativeLeafInline: targetMethod
			 nargs: expectedNargs
			 rcvrClassIdx: rcvrClassIdx ]) ifTrue: [
		| doneBlk ovfIdxBlk retSlot retVal callArgs |
		doneBlk := function appendBlock: 'leaf_done_r' , ruleIdx asString.
		ovfIdxBlk := function appendBlock: 'leaf_ovf_r' , ruleIdx asString.
		callArgs := arity > 1
			            ifTrue: [ argOops copyFrom: 2 to: arity ]
			            ifFalse: [ #(  ) ].
		retSlot := LLVMAOTSpeculativeInliner
			           emitStandaloneLeafBodyFor: targetMethod
			           onBuilder: builder
			           function: function
			           module: module
			           rcvr: (argOops at: 1)
			           args: callArgs
			           vmNil: vmNilVal
			           vmTrue: vmTrueVal
			           vmFalse: vmFalseVal
			           prefix: 'gd_r' , ruleIdx asString
			           doneBlock: doneBlk
			           fallbackBlock: ovfIdxBlk.

		builder positionAtEnd: doneBlk.
		retVal := builder load: LLVMType i64 from: retSlot align: 8.
		builder store: retVal to: outValArg align: 8.
		builder ret: (LLVMValue i32: 1).

		builder positionAtEnd: ovfIdxBlk.
		builder store: (LLVMValue i64: ruleIdx) to: outValArg align: 8.
		builder ret: (LLVMValue i32: 2).
		^ self ].

	builder store: (LLVMValue i64: ruleIdx) to: outValArg align: 8.
	builder ret: (LLVMValue i32: 2)
]

{ #category : 'private - lowering' }
LLVMGenericDecisionTreeCompiler >> emitSinglePositionGuardPosition: posIndex kind: kind start: startTag span: spanTag labelPrefix: pfx thenBlock: thenBlk failBlock: failBlk [

	| tag |
	tag := argTags at: posIndex.
	kind = 1 ifTrue: [
		^ builder
			  condBr: (builder icmp: #eq lhs: tag rhs: (LLVMValue i64: startTag))
			  then: thenBlk
			  else: failBlk ].
	kind = 2 ifTrue: [
		| pre isMapped chkBlk diff ok |
		startTag <= 0 ifTrue: [ ^ builder br: missBlock ].
		pre := argPreorders at: posIndex.
		isMapped := builder icmp: #ne lhs: pre rhs: (LLVMValue i32: 0).
		chkBlk := function appendBlock: pfx , '_pre'.
		builder condBrLikely: isMapped trueBlock: chkBlk falseBlock: missBlock.

		builder positionAtEnd: chkBlk.
		diff := builder sub: pre and: (LLVMValue i32: startTag).
		ok := builder icmp: #ule lhs: diff rhs: (LLVMValue i32: spanTag).
		^ builder condBr: ok then: thenBlk else: failBlk ].
	kind = 3 ifTrue: [
		| pre isMapped mapBlk bitsetOop bitsetPtr hdr64 ns byteLen byteIdx inBnd bitBlk byteVal bitShift bitMask hasBit |
		pre := argPreorders at: posIndex.
		isMapped := builder icmp: #ne lhs: pre rhs: (LLVMValue i32: 0).
		mapBlk := function appendBlock: pfx , '_tm'.
		builder condBrLikely: isMapped trueBlock: mapBlk falseBlock: missBlock.

		builder positionAtEnd: mapBlk.
		bitsetOop := builder
			             load: LLVMType i64
			             from: (builder gepI8: traitTablesPtrVal offset: 8 + ((startTag - 1) * 8))
			             align: 8
			             tbaa: module tbaaSpurPayloadId.
		bitsetPtr := self
			             emitGuardHeapObject: bitsetOop
			             labelPrefix: pfx , '_bs'
			             failBlock: missBlock.
		hdr64 := builder
			         load: LLVMType i64
			         from: bitsetPtr
			         align: 8
			         tbaa: module tbaaSpurHeaderId.
		ns := LLVMAOTRuntimeABI
			      emitSpurNumSlotsOn: builder
			      function: function
			      objectPtr: bitsetPtr
			      header64: hdr64.
		byteLen := builder
			           sub: (builder shl: ns by: (LLVMValue i64: 3))
			           and: (builder
					            and: (builder lshr: hdr64 by: (LLVMValue i64: LLVMAOTFrameModel spurFormatShift))
					            and: (LLVMValue i64: 7)).
		byteIdx := builder lshr: tag by: (LLVMValue i64: 3).
		inBnd := builder icmp: #ult lhs: byteIdx rhs: byteLen.
		bitBlk := function appendBlock: pfx , '_bit'.
		"Out-of-bounds bitset index delegates to VM C trait-walk fallback (ret 0)."
		builder condBrLikely: inBnd trueBlock: bitBlk falseBlock: missBlock.

		builder positionAtEnd: bitBlk.
		byteVal := builder
			           load: LLVMType i8
			           from: (builder
					            gepI8: bitsetPtr
					            offset: (builder add: (LLVMValue i64: 8) and: byteIdx))
			           align: 1
			           tbaa: module tbaaSpurPayloadId.
		bitShift := builder trunc: (builder and: tag and: (LLVMValue i64: 7)) to: LLVMType i8.
		bitMask := builder shl: (LLVMValue i8: 1) by: bitShift.
		hasBit := builder
			          icmp: #ne
			          lhs: (builder and: byteVal and: bitMask)
			          rhs: (LLVMValue i8: 0).
		^ builder condBr: hasBit then: thenBlk else: failBlk ].
	builder br: missBlock
]

{ #category : 'private - predicates' }
LLVMGenericDecisionTreeCompiler >> emitSlotOrNonEmptyPredicateKind: kind threshold: thresholdInt oop: argOop labelPrefix: pfx thenBlock: thenBlk failBlock: failBlk [

	| objPtr hdr64 fmt isVarIvar chkPureBlk isPureIdx idxBlk ns is64 is32 is16 len32 len16 len8 len cmp |
	objPtr := self emitGuardHeapObject: argOop labelPrefix: pfx failBlock: failBlk.
	hdr64 := builder
		         load: LLVMType i64
		         from: objPtr
		         align: 8
		         tbaa: module tbaaSpurHeaderId.
	fmt := builder
		       and: (builder lshr: hdr64 by: (LLVMValue i64: LLVMAOTFrameModel spurFormatShift))
		       and: (LLVMValue i64: LLVMAOTFrameModel spurFormatMask).

	"Formats 3 and 4 have instSize in the class format word; delegate rare fmt 3..4 to VM C fallback."
	isVarIvar := builder
		             icmp: #ule
		             lhs: (builder sub: fmt and: (LLVMValue i64: 3))
		             rhs: (LLVMValue i64: 1).
	chkPureBlk := function appendBlock: pfx , '_cp'.
	builder condBrUnlikely: isVarIvar trueBlock: missBlock falseBlock: chkPureBlk.

	builder positionAtEnd: chkPureBlk.
	isPureIdx := builder
		             or: (builder icmp: #eq lhs: fmt rhs: (LLVMValue i64: 2))
		             and: (builder
				              icmp: #ule
				              lhs: (builder sub: fmt and: (LLVMValue i64: 9))
				              rhs: (LLVMValue i64: 14)).
	idxBlk := function appendBlock: pfx , '_idx'.
	builder condBr: isPureIdx then: idxBlk else: failBlk.

	builder positionAtEnd: idxBlk.
	ns := LLVMAOTRuntimeABI
		      emitSpurNumSlotsOn: builder
		      function: function
		      objectPtr: objPtr
		      header64: hdr64.
	is64 := builder
		        or: (builder icmp: #eq lhs: fmt rhs: (LLVMValue i64: 2))
		        and: (builder icmp: #eq lhs: fmt rhs: (LLVMValue i64: 9)).
	is32 := builder
		        icmp: #ule
		        lhs: (builder sub: fmt and: (LLVMValue i64: 10))
		        rhs: (LLVMValue i64: 1).
	is16 := builder
		        icmp: #ule
		        lhs: (builder sub: fmt and: (LLVMValue i64: 12))
		        rhs: (LLVMValue i64: 3).
	len32 := builder
		         sub: (builder shl: ns by: (LLVMValue i64: 1))
		         and: (builder and: fmt and: (LLVMValue i64: 1)).
	len16 := builder
		         sub: (builder shl: ns by: (LLVMValue i64: 2))
		         and: (builder and: fmt and: (LLVMValue i64: 3)).
	len8 := builder
		        sub: (builder shl: ns by: (LLVMValue i64: 3))
		        and: (builder and: fmt and: (LLVMValue i64: 7)).
	len := builder
		       select: is64
		       then: ns
		       else: (builder
				        select: is32
				        then: len32
				        else: (builder select: is16 then: len16 else: len8)).
	cmp := (kind = 3 or: [ kind = 7 ])
		       ifTrue: [ builder icmp: #uge lhs: len rhs: (LLVMValue i64: thresholdInt) ]
		       ifFalse: [ builder icmp: #ult lhs: len rhs: (LLVMValue i64: thresholdInt) ].
	builder condBr: cmp then: thenBlk else: failBlk
]

{ #category : 'private - leaf execution' }
LLVMGenericDecisionTreeCompiler >> inlineableReceiverClassIdxForRule: ruleArray [
	"Answer the concrete Spur64 receiver classIndex when position 0 is either an exact class (matchKind = 1) or a leaf class with zero subclasses (matchKind = 2, span = 0, start > 0), AND targetMethod's methodClass is compatible with rcvrType (C1 defense-in-depth), or nil otherwise."

	| rcvrType rcvrKind rcvrStart rcvrSpan targetMethod methodCls ci |
	rcvrType := (ruleArray at: 1) at: 1.
	rcvrKind := (ruleArray at: 2) at: 1.
	targetMethod := ruleArray at: 6.
	(rcvrType notNil and: [
		 rcvrType isBehavior and: [ (LLVMGenericDispatch isTraitObject: rcvrType) not ] ])
		ifFalse: [ ^ nil ].
	((LLVMGenericDispatch isCompiledMethodObject: targetMethod) and: [
		 (LLVMGenericDispatch isGenericStub: targetMethod) not ]) ifFalse: [ ^ nil ].
	methodCls := targetMethod methodClass.
	(methodCls notNil and: [
		 methodCls isBehavior and: [
			 (LLVMGenericDispatch isTraitObject: methodCls) not and: [
				 rcvrType includesBehavior: methodCls ] ] ]) ifFalse: [ ^ nil ].
	rcvrKind = 1 ifTrue: [
		ci := (ruleArray at: 3) at: 1.
		^ ci > 0 ifTrue: [ ci ] ifFalse: [ nil ] ].
	rcvrKind = 2 ifTrue: [
		rcvrStart := (ruleArray at: 3) at: 1.
		rcvrSpan := (ruleArray at: 4) at: 1.
		(rcvrStart > 0 and: [ rcvrSpan = 0 ]) ifFalse: [ ^ nil ].
		ci := LLVMGenericDispatch classTagForClass: rcvrType.
		^ ci > 0 ifTrue: [ ci ] ifFalse: [ nil ] ].
	^ nil
]

{ #category : 'private - analysis' }
LLVMGenericDecisionTreeCompiler >> isAllExactRule: ruleArray [

	| kinds |
	kinds := ruleArray at: 2.
	^ (1 to: arity) allSatisfy: [ :p | (kinds at: p) = 1 ]
]

{ #category : 'private - analysis' }
LLVMGenericDecisionTreeCompiler >> partitionSwitchAndCascadeEntriesFrom: orderedEntries [
	"Decide exact-switch membership per packed exact-key group (H1):
	A group enters the O(1) switch ONLY if:
	  1. No member of the group has any conflictPeers OR appears in any rule's conflictPeers (in either direction); AND
	  2. Every member of the group strictly dominates every non-switch rule that can overlap it.
	Otherwise the entire exact-key group stays in the cascade in topological order."

	| conflictedSet groupsByKey nonExactEntries eligibleSwitchSet switchEntries cascadeEntries |
	arity <= 2 ifFalse: [ ^ { #(  ). orderedEntries } ].

	conflictedSet := IdentitySet new.
	orderedEntries do: [ :entry |
		| peers |
		peers := entry at: #conflictPeers.
		peers isNotEmpty ifTrue: [
			conflictedSet add: entry.
			peers do: [ :peer | conflictedSet add: peer ] ] ].

	groupsByKey := Dictionary new.
	nonExactEntries := OrderedCollection new.
	orderedEntries do: [ :entry |
		| rule |
		rule := entry at: #rule.
		(self isAllExactRule: rule)
			ifTrue: [
				| key |
				key := self packedExactKeyForRule: rule.
				(groupsByKey at: key ifAbsentPut: [ OrderedCollection new ]) add: entry ]
			ifFalse: [ nonExactEntries add: entry ] ].

	eligibleSwitchSet := IdentitySet new.
	groupsByKey valuesDo: [ :group |
		| groupClean |
		groupClean := (group noneSatisfy: [ :member | conflictedSet includes: member ]) and: [
			              nonExactEntries noneSatisfy: [ :cascEntry |
				              | cascRule |
				              cascRule := cascEntry at: #rule.
				              group anySatisfy: [ :member |
					              | memberRule |
					              memberRule := member at: #rule.
					              (self rule: cascRule canOverlapWith: memberRule) and: [
						              (LLVMGenericDispatch
							               rule: memberRule
							               dominates: cascRule
							               inPolicy: policySymbol
							               descriptor: descriptor) not ] ] ] ].
		groupClean ifTrue: [ group do: [ :member | eligibleSwitchSet add: member ] ] ].

	switchEntries := OrderedCollection new.
	cascadeEntries := OrderedCollection new.
	orderedEntries do: [ :entry |
		(eligibleSwitchSet includes: entry)
			ifTrue: [ switchEntries add: entry ]
			ifFalse: [ cascadeEntries add: entry ] ].
	^ { switchEntries asArray. cascadeEntries asArray }
]

{ #category : 'private - analysis' }
LLVMGenericDecisionTreeCompiler >> packedExactKeyForRule: ruleArray [

	| starts |
	starts := ruleArray at: 3.
	arity = 1 ifTrue: [ ^ starts at: 1 ].
	^ (starts at: 1) bitOr: ((starts at: 2) bitShift: 32)
]

{ #category : 'private - analysis' }
LLVMGenericDecisionTreeCompiler >> populateConflictPeersForOrderedEntries: orderedEntries [
	"For each rule entry k, collect all later entries j > k that are NOT dominated by entry k under policySymbol yet CAN simultaneously match a runtime argument tuple."

	1 to: orderedEntries size do: [ :k |
		| entryK ruleK peers |
		entryK := orderedEntries at: k.
		ruleK := entryK at: #rule.
		peers := OrderedCollection new.
		k + 1 to: orderedEntries size do: [ :j |
			| entryJ ruleJ |
			entryJ := orderedEntries at: j.
			ruleJ := entryJ at: #rule.
			((LLVMGenericDispatch
				  rule: ruleK
				  dominates: ruleJ
				  inPolicy: policySymbol
				  descriptor: descriptor) not and: [
				 self rule: ruleK canOverlapWith: ruleJ ]) ifTrue: [
				peers add: entryJ ] ].
		entryK at: #conflictPeers put: peers asArray ]
]

{ #category : 'private - analysis' }
LLVMGenericDecisionTreeCompiler >> positionCanOverlapRule: ruleA andRule: ruleB at: posIndex [

	| kindA kindB typeA typeB startA spanA startB spanB preTbl traitTbls |
	kindA := (ruleA at: 2) at: posIndex.
	kindB := (ruleB at: 2) at: posIndex.
	(kindA = 0 or: [ kindB = 0 ]) ifTrue: [ ^ true ].

	(kindA <= 2 and: [ kindB <= 2 ]) ifTrue: [
		typeA := (ruleA at: 1) at: posIndex.
		typeB := (ruleB at: 1) at: posIndex.
		typeA == typeB ifTrue: [ ^ true ].
		(kindA = 1 and: [ kindB = 1 ]) ifTrue: [ ^ false ].
		kindA = 1 ifTrue: [ ^ typeA inheritsFrom: typeB ].
		kindB = 1 ifTrue: [ ^ typeB inheritsFrom: typeA ].
		startA := (ruleA at: 3) at: posIndex.
		spanA := (ruleA at: 4) at: posIndex.
		startB := (ruleB at: 3) at: posIndex.
		spanB := (ruleB at: 4) at: posIndex.
		(startA > 0 and: [ startB > 0 ]) ifTrue: [
			^ startA <= (startB + spanB) and: [ startB <= (startA + spanA) ] ].
		^ (typeA inheritsFrom: typeB) or: [ typeB inheritsFrom: typeA ] ].

	traitTbls := descriptor at: 7.
	(kindA = 3 and: [ kindB = 3 ]) ifTrue: [
		| bsA bsB minLen |
		bsA := traitTbls ifNotNil: [ traitTbls at: ((ruleA at: 3) at: posIndex) ifAbsent: [ nil ] ].
		bsB := traitTbls ifNotNil: [ traitTbls at: ((ruleB at: 3) at: posIndex) ifAbsent: [ nil ] ].
		(bsA isNil or: [ bsB isNil ]) ifTrue: [ ^ true ].
		minLen := bsA size min: bsB size.
		1 to: minLen do: [ :bi |
			(((bsA at: bi) bitAnd: (bsB at: bi)) ~= 0) ifTrue: [ ^ true ] ].
		^ false ].

	"One is class (kind 1 or 2), one is trait (kind 3)"
	preTbl := descriptor at: 6.
	^ kindA = 3
		  ifTrue: [
			  self
				  traitId: ((ruleA at: 3) at: posIndex)
				  canOverlapClassRule: ruleB
				  at: posIndex
				  preorderTable: preTbl
				  traitTables: traitTbls ]
		  ifFalse: [
			  self
				  traitId: ((ruleB at: 3) at: posIndex)
				  canOverlapClassRule: ruleA
				  at: posIndex
				  preorderTable: preTbl
				  traitTables: traitTbls ]
]

{ #category : 'private - analysis' }
LLVMGenericDecisionTreeCompiler >> rule: ruleA canOverlapWith: ruleB [

	^ (1 to: arity) allSatisfy: [ :p |
		  self positionCanOverlapRule: ruleA andRule: ruleB at: p ]
]

{ #category : 'accessing' }
LLVMGenericDecisionTreeCompiler >> symbolName [

	^ symbolName
]

{ #category : 'accessing' }
LLVMGenericDecisionTreeCompiler >> symbolName: aString [

	symbolName := aString
]

{ #category : 'accessing' }
LLVMGenericDecisionTreeCompiler >> targetLayout [

	^ targetLayout ifNil: [ targetLayout := LLVMTargetLayout defaultOffline ]
]

{ #category : 'accessing' }
LLVMGenericDecisionTreeCompiler >> targetLayout: anLLVMTargetLayout [

	targetLayout := anLLVMTargetLayout
]

{ #category : 'private - analysis' }
LLVMGenericDecisionTreeCompiler >> topologicallyOrderRuleEntries: indexedEntries [

	| remaining ordered |
	remaining := indexedEntries asOrderedCollection.
	ordered := OrderedCollection new: remaining size.
	[ remaining isNotEmpty ] whileTrue: [
		| nextIdx |
		nextIdx := remaining findFirst: [ :cand |
			           remaining noneSatisfy: [ :other |
				           other ~~ cand and: [
					           LLVMGenericDispatch
						           rule: (other at: #rule)
						           dominates: (cand at: #rule)
						           inPolicy: policySymbol
						           descriptor: descriptor ] ] ].
		nextIdx = 0 ifTrue: [ nextIdx := 1 ].
		ordered add: (remaining removeAt: nextIdx) ].
	^ ordered asArray
]

{ #category : 'private - analysis' }
LLVMGenericDecisionTreeCompiler >> traitId: traitId canOverlapClassRule: classRule at: posIndex preorderTable: preTbl traitTables: traitTbls [

	| bitset kind start span |
	bitset := traitTbls ifNotNil: [ traitTbls at: traitId ifAbsent: [ nil ] ].
	bitset ifNil: [ ^ true ].
	kind := (classRule at: 2) at: posIndex.
	start := (classRule at: 3) at: posIndex.
	span := (classRule at: 4) at: posIndex.
	kind = 1 ifTrue: [
		| byteIdx |
		byteIdx := (start bitShift: -3) + 1.
		byteIdx > bitset size ifTrue: [ ^ false ].
		^ ((bitset at: byteIdx) bitAnd: (1 bitShift: (start bitAnd: 7))) ~= 0 ].
	preTbl ifNil: [ ^ true ].
	1 to: bitset size do: [ :byteIdx |
		| bVal |
		bVal := bitset at: byteIdx.
		bVal ~= 0 ifTrue: [
			0 to: 7 do: [ :bit |
				((bVal bitAnd: (1 bitShift: bit)) ~= 0) ifTrue: [
					| ci pre |
					ci := ((byteIdx - 1) bitShift: 3) + bit.
					pre := ci + 1 <= preTbl size
						       ifTrue: [ preTbl at: ci + 1 ]
						       ifFalse: [ 0 ].
					(pre >= start and: [ pre - start <= span ]) ifTrue: [ ^ true ] ] ] ] ].
	^ false
]
