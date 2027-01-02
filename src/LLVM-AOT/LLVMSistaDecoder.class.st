"
I decode Spur64 SistaV1 bytecodes (including `extA` 224 and `extB` 225 prefixes), compute static expression-stack depth at every reachable PC, verify CFG closure and stack consistency, and extract loop-header OSR targets and temp usage.
"
Class {
	#name : 'LLVMSistaDecoder',
	#superclass : 'Object',
	#instVars : [
		'bytecodes',
		'instructions',
		'byPc',
		'depthAt',
		'maxStackDepth',
		'backEdgeTargets',
		'readTemps',
		'writtenTemps',
		'liveTempsByPc',
		'liveStackByPc',
		'usesRemoteTemps',
		'usesThisContext',
		'usesSuperSend',
		'usesClosures'
	],
	#category : 'LLVM-AOT',
	#package : 'LLVM-AOT'
}

{ #category : 'instance creation' }
LLVMSistaDecoder class >> decodeBytecodes: aByteArray [

	^ self new
		  decodeBytecodes: aByteArray;
		  yourself
]

{ #category : 'instance creation' }
LLVMSistaDecoder class >> decodeInstructionsOnlyForMethod: aCompiledMethod [
	"Decode raw SistaV1 instructions without CFG/stack-depth rejection (for X-Ray inspection of ineligible/primitive methods)."

	| start end bytes |
	start := aCompiledMethod initialPC.
	end := aCompiledMethod endPC.
	bytes := end < start
		         ifTrue: [ ByteArray new ]
		         ifFalse: [
			         | ba |
			         ba := ByteArray new: end - start + 1.
			         start to: end do: [ :i | ba at: i - start + 1 put: (aCompiledMethod at: i) ].
			         ba ].
	^ self new
		  decodeInstructionsOnlyFromBytecodes: bytes;
		  yourself
]

{ #category : 'instance creation' }
LLVMSistaDecoder class >> decodeMethod: aCompiledMethod [

	| start end bytes |
	start := aCompiledMethod initialPC.
	end := aCompiledMethod endPC.
	bytes := end < start
		         ifTrue: [ ByteArray new ]
		         ifFalse: [
			         | ba |
			         ba := ByteArray new: end - start + 1.
			         start to: end do: [ :i | ba at: i - start + 1 put: (aCompiledMethod at: i) ].
			         ba ].
	^ self decodeBytecodes: bytes
]

{ #category : 'constants' }
LLVMSistaDecoder class >> maxStackDepthLimit [

	^ 48
]

{ #category : 'constants' }
LLVMSistaDecoder class >> specialSelectorArgCounts [
	"Argument counts for SistaV1 special selector sends (opcodes 96..127)."

	^ #( 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 2 0 0 1 0 1 0 1 0 1 1 0 1 0 0 )
]

{ #category : 'accessing' }
LLVMSistaDecoder >> backEdgeTargets [

	^ backEdgeTargets
]

{ #category : 'accessing' }
LLVMSistaDecoder >> byPc [

	^ byPc
]

{ #category : 'accessing' }
LLVMSistaDecoder >> bytecodes [

	^ bytecodes
]

{ #category : 'private' }
LLVMSistaDecoder >> computeStackDepthsAndCFG [

	| work specialNArgs targetsSet n |
	n := bytecodes size.
	depthAt := Dictionary new.
	depthAt at: 0 put: 0.
	work := OrderedCollection with: 0.
	maxStackDepth := 0.
	targetsSet := Set new.
	readTemps := Set new.
	writtenTemps := Set new.
	usesRemoteTemps := false.
	usesThisContext := false.
	usesSuperSend := false.
	usesClosures := false.
	specialNArgs := self class specialSelectorArgCounts.

	[ work isNotEmpty ] whileTrue: [
		| cur ins op d dOut |
		cur := work removeLast.
		ins := byPc at: cur ifAbsent: [
			       LLVMOrcUnsupportedMethod signal: 'Invalid jump target pc ' , cur asString ].
		op := ins opcode.
		d := depthAt at: cur.

		self recordTempUsageFor: ins.
		self recordFeatureUsageFor: ins.
		dOut := nil.

		(op between: 0 and: 83) ifTrue: [
			dOut := d + 1 ].
		(op between: 88 and: 91) ifTrue: [
			dOut := d ].
		op = 92 ifTrue: [
			d < 1 ifTrue: [
				LLVMOrcUnsupportedMethod signal: 'Stack underflow on returnTop at pc ' , cur asString ].
			dOut := d - 1 ].
		op = 95 ifTrue: [
			dOut := d ].
		(op between: 96 and: 127) ifTrue: [
			| na |
			na := specialNArgs at: op - 95.
			d < (na + 1) ifTrue: [
				LLVMOrcUnsupportedMethod signal: 'Stack underflow on special send ' , op asString , ' at pc ' , cur asString ].
			dOut := d - na ].
		(op between: 128 and: 143) ifTrue: [
			d < 1 ifTrue: [
				LLVMOrcUnsupportedMethod signal: 'Stack underflow on send0 at pc ' , cur asString ].
			dOut := d ].
		(op between: 144 and: 159) ifTrue: [
			d < 2 ifTrue: [
				LLVMOrcUnsupportedMethod signal: 'Stack underflow on send1 at pc ' , cur asString ].
			dOut := d - 1 ].
		(op between: 160 and: 175) ifTrue: [
			d < 3 ifTrue: [
				LLVMOrcUnsupportedMethod signal: 'Stack underflow on send2 at pc ' , cur asString ].
			dOut := d - 2 ].
		((op between: 176 and: 183) or: [ op = 237 ]) ifTrue: [
			dOut := d.
			ins isBackwardJump ifTrue: [ targetsSet add: ins jumpTarget ] ].
		((op between: 184 and: 199) or: [ op = 238 or: [ op = 239 ] ]) ifTrue: [
			d < 1 ifTrue: [
				LLVMOrcUnsupportedMethod signal: 'Stack underflow on conditional jump at pc ' , cur asString ].
			dOut := d - 1.
			ins isBackwardJump ifTrue: [ targetsSet add: ins jumpTarget ] ].
		(op between: 200 and: 216) ifTrue: [
			d < 1 ifTrue: [
				LLVMOrcUnsupportedMethod signal: 'Stack underflow on pop/store opcode ' , op asString , ' at pc ' , cur asString ].
			dOut := d - 1 ].
		(#( 226 227 228 229 232 233 251 ) includes: op) ifTrue: [
			dOut := d + 1 ].
		op = 231 ifTrue: [
			| k |
			k := ins pushNewArrayCount.
			ins pushNewArrayPopValues
				ifTrue: [
					d < k ifTrue: [
						LLVMOrcUnsupportedMethod signal: 'Stack underflow on pushNewArray at pc ' , cur asString ].
					dOut := d - k + 1 ]
				ifFalse: [ dOut := d + 1 ] ].
		(op = 233 and: [ ins charCode < 0 ]) ifTrue: [
			LLVMOrcUnsupportedMethod signal: 'Negative extB on push Character at pc ' , cur asString ].
		(op = 234 or: [ op = 235 ]) ifTrue: [
			| na |
			(ins hasExtB and: [ ins extB < 0 ]) ifTrue: [
				LLVMOrcUnsupportedMethod signal: 'Negative extB on extended send at pc ' , cur asString ].
			(op = 234 and: [ ins hasExtB and: [ ins extB > 31 ] ]) ifTrue: [
				LLVMOrcUnsupportedMethod signal: 'Unsupported extB on opcode 234 at pc ' , cur asString ].
			(op = 235 and: [ ins hasExtB and: [ ins extB >= 64 ] ]) ifTrue: [
				LLVMOrcUnsupportedMethod signal: 'Unsupported directedSuperclassSend (extB >= 64) on opcode 235 at pc ' , cur asString ].
			na := ins sendNumArgs.
			d < (na + 1) ifTrue: [
				LLVMOrcUnsupportedMethod signal: 'Stack underflow on extended send at pc ' , cur asString ].
			dOut := d - na ].
		(#( 240 242 253 ) includes: op) ifTrue: [
			d < 1 ifTrue: [
				LLVMOrcUnsupportedMethod signal: 'Stack underflow on pop-store opcode ' , op asString , ' at pc ' , cur asString ].
			dOut := d - 1 ].
		(#( 243 245 252 ) includes: op) ifTrue: [
			d < 1 ifTrue: [
				LLVMOrcUnsupportedMethod signal: 'Stack underflow on store opcode ' , op asString , ' at pc ' , cur asString ].
			dOut := d ].
		op = 249 ifTrue: [
			| popN |
			popN := ins closurePopCount.
			d < popN ifTrue: [
				LLVMOrcUnsupportedMethod signal: 'Stack underflow on pushFullClosure at pc ' , cur asString ].
			dOut := d - popN + 1 ].

		dOut ifNil: [
			LLVMOrcUnsupportedMethod signal: 'Unsupported SistaV1 opcode ' , op asString , ' at pc ' , cur asString ].
		ins stackEffect: dOut - d.
		maxStackDepth := (maxStackDepth max: d) max: dOut.
		dOut > self class maxStackDepthLimit ifTrue: [
			LLVMOrcUnsupportedMethod signal: 'Static stack depth ' , dOut asString , ' exceeds limit ' , self class maxStackDepthLimit asString ].

		ins successorPcs do: [ :s |
			(s < 0 or: [ s >= n ]) ifTrue: [
				LLVMOrcUnsupportedMethod signal: 'Out-of-bounds target pc ' , s asString , ' from pc ' , cur asString ].
			(depthAt includesKey: s)
				ifTrue: [
					(depthAt at: s) ~= dOut ifTrue: [
						LLVMOrcUnsupportedMethod signal:
							'Stack depth mismatch at pc ' , s asString , ': '
							, (depthAt at: s) asString , ' vs ' , dOut asString ] ]
				ifFalse: [
					depthAt at: s put: dOut.
					work add: s ] ] ].

	backEdgeTargets := targetsSet asArray sorted
]

{ #category : 'private' }
LLVMSistaDecoder >> computeLiveness [
	"Iterate the backward dataflow over the reachable instructions until no set grows."

	| reachable changed |
	liveTempsByPc := Dictionary new.
	liveStackByPc := Dictionary new.
	reachable := self reachableInstructions.
	reachable do: [ :ins |
		liveTempsByPc at: ins pc put: Set new.
		liveStackByPc at: ins pc put: Set new ].
	[
	changed := false.
	reachable reverseDo: [ :ins |
		| temps stack oldSize |
		temps := Set new.
		stack := Set new.
		ins successorPcs do: [ :pc |
			temps addAll: (liveTempsByPc at: pc).
			stack addAll: (liveStackByPc at: pc) ].
		ins transferLivenessAtDepth: (self depthAtPc: ins pc) temps: temps stack: stack.
		oldSize := (liveTempsByPc at: ins pc) size + (liveStackByPc at: ins pc) size.
		liveTempsByPc at: ins pc put: temps.
		liveStackByPc at: ins pc put: stack.
		temps size + stack size > oldSize ifTrue: [ changed := true ] ].
	changed ] whileTrue
]

{ #category : 'decoding' }
LLVMSistaDecoder >> decodeBytecodes: aByteArray [

	self decodeInstructionsOnlyFromBytecodes: aByteArray.
	self computeStackDepthsAndCFG
]

{ #category : 'decoding' }
LLVMSistaDecoder >> decodeInstructionsOnlyFromBytecodes: aByteArray [

	| n pc |
	bytecodes := aByteArray.
	n := aByteArray size.
	depthAt := Dictionary new.
	backEdgeTargets := #(  ).
	liveTempsByPc := nil.
	liveStackByPc := nil.
	n = 0 ifTrue: [
		LLVMOrcUnsupportedMethod signal: 'Empty bytecode array' ].
	instructions := OrderedCollection new.
	byPc := Dictionary new.
	pc := 0.
	[ pc < n ] whileTrue: [
		| startPc extA extB hasExtA hasExtB op blen opArg raw ins isJmp isCond tgt |
		startPc := pc.
		extA := 0.
		extB := 0.
		hasExtA := false.
		hasExtB := false.
		[ pc < n and: [ (aByteArray at: pc + 1) = 224 or: [ (aByteArray at: pc + 1) = 225 ] ] ]
			whileTrue: [
				| b0 b1 |
				pc + 1 >= n ifTrue: [
					LLVMOrcUnsupportedMethod signal: 'Truncated extension prefix at pc ' , pc asString ].
				b0 := aByteArray at: pc + 1.
				b1 := aByteArray at: pc + 2.
				b0 = 224
					ifTrue: [
						extA := (extA bitShift: 8) bitOr: b1.
						hasExtA := true ]
					ifFalse: [
						| signed |
						signed := (hasExtB not and: [ b1 >= 128 ])
							          ifTrue: [ b1 - 256 ]
							          ifFalse: [ b1 ].
						extB := (extB bitShift: 8) + signed.
						hasExtB := true ].
				pc := pc + 2 ].
		pc >= n ifTrue: [
			LLVMOrcUnsupportedMethod signal: 'Dangling extension prefix at end of bytecode' ].
		op := aByteArray at: pc + 1.
		op < 224
			ifTrue: [
				blen := (pc - startPc) + 1.
				opArg := nil ]
			ifFalse: [
				op < 248
					ifTrue: [
						pc + 1 >= n ifTrue: [
							LLVMOrcUnsupportedMethod signal: 'Truncated 2-byte instruction at pc ' , startPc asString ].
						blen := (pc - startPc) + 2.
						opArg := aByteArray at: pc + 2 ]
					ifFalse: [
						pc + 2 >= n ifTrue: [
							LLVMOrcUnsupportedMethod signal: 'Truncated 3-byte instruction at pc ' , startPc asString ].
						blen := (pc - startPc) + 3.
						opArg := aByteArray at: pc + 2 ] ].
		raw := aByteArray copyFrom: startPc + 1 to: startPc + blen.
		isJmp := false.
		isCond := false.
		tgt := nil.
		(op between: 176 and: 183) ifTrue: [
			isJmp := true.
			tgt := startPc + blen + (op bitAnd: 7) + 1 ].
		(op between: 184 and: 199) ifTrue: [
			isJmp := true.
			isCond := true.
			tgt := startPc + blen + (op bitAnd: 7) + 1 ].
		op = 237 ifTrue: [
			| off |
			isJmp := true.
			off := opArg + (hasExtB ifTrue: [ extB bitShift: 8 ] ifFalse: [ 0 ]).
			tgt := startPc + blen + off ].
		(op = 238 or: [ op = 239 ]) ifTrue: [
			| off |
			isJmp := true.
			isCond := true.
			off := opArg + (hasExtB ifTrue: [ extB bitShift: 8 ] ifFalse: [ 0 ]).
			tgt := startPc + blen + off ].

		ins := LLVMSistaInstruction new
			       pc: startPc;
			       nextPc: startPc + blen;
			       byteLength: blen;
			       opcode: op;
			       operand: opArg;
			       rawBytes: raw;
			       extA: extA;
			       extB: extB;
			       hasExtA: hasExtA;
			       hasExtB: hasExtB;
			       isJump: isJmp;
			       isConditionalJump: isCond;
			       jumpTarget: tgt;
			       stackEffect: 0;
			       yourself.
		instructions add: ins.
		byPc at: startPc put: ins.
		pc := startPc + blen ]
]

{ #category : 'accessing' }
LLVMSistaDecoder >> depthAt [

	^ depthAt
]

{ #category : 'accessing' }
LLVMSistaDecoder >> depthAtPc: aPc [

	^ depthAt at: aPc
]

{ #category : 'testing' }
LLVMSistaDecoder >> hasBackwardJump [

	^ backEdgeTargets isNotEmpty
]

{ #category : 'accessing' }
LLVMSistaDecoder >> instructions [

	^ instructions
]

{ #category : 'accessing' }
LLVMSistaDecoder >> liveStackAtPc: aPc [
	"The 1-based stack positions whose value is still needed before the instruction at aPc. Empty when aPc is not reachable."

	liveStackByPc ifNil: [ self computeLiveness ].
	^ liveStackByPc at: aPc ifAbsent: [ #(  ) ]
]

{ #category : 'accessing' }
LLVMSistaDecoder >> liveTempsAtPc: aPc [
	"The 0-based temps whose value is still needed before the instruction at aPc. Empty when aPc is not reachable."

	liveTempsByPc ifNil: [ self computeLiveness ].
	^ liveTempsByPc at: aPc ifAbsent: [ #(  ) ]
]

{ #category : 'accessing' }
LLVMSistaDecoder >> maxStackDepth [

	^ maxStackDepth
]

{ #category : 'accessing' }
LLVMSistaDecoder >> osrPCs [
	"Loop-header OSR target PCs, including PC 0 whenever the method contains loops."

	backEdgeTargets isEmpty ifTrue: [ ^ #(  ) ].
	((depthAt includesKey: 0) and: [ (backEdgeTargets includes: 0) not ]) ifTrue: [
		^ #( 0 ) , backEdgeTargets ].
	^ backEdgeTargets copy
]

{ #category : 'accessing' }
LLVMSistaDecoder >> reachableInstructions [

	^ instructions select: [ :ins | depthAt includesKey: ins pc ]
]

{ #category : 'accessing' }
LLVMSistaDecoder >> reachablePCs [

	^ self reachableInstructions collect: [ :ins | ins pc ]
]

{ #category : 'accessing' }
LLVMSistaDecoder >> readTemps [

	^ readTemps
]

{ #category : 'private' }
LLVMSistaDecoder >> recordFeatureUsageFor: anInstruction [

	| op |
	op := anInstruction opcode.
	(op between: 251 and: 253) ifTrue: [ usesRemoteTemps := true ].
	op = 82 ifTrue: [ usesThisContext := true ].
	op = 235 ifTrue: [ usesSuperSend := true ].
	(op = 249 or: [ op = 121 or: [ op = 122 ] ]) ifTrue: [ usesClosures := true ]
]

{ #category : 'private' }
LLVMSistaDecoder >> recordTempUsageFor: anInstruction [

	| op |
	op := anInstruction opcode.
	((op between: 64 and: 75) or: [ op = 229 ]) ifTrue: [
		readTemps add: anInstruction tempIndex ].
	((op between: 208 and: 215) or: [ op = 242 or: [ op = 245 ] ]) ifTrue: [
		writtenTemps add: anInstruction tempIndex ].
	(op between: 251 and: 253) ifTrue: [
		readTemps add: anInstruction remoteTempVectorIndex ]
]

{ #category : 'testing' }
LLVMSistaDecoder >> usesClosures [

	^ usesClosures == true
]

{ #category : 'testing' }
LLVMSistaDecoder >> usesRemoteTemps [

	^ usesRemoteTemps == true
]

{ #category : 'testing' }
LLVMSistaDecoder >> usesSuperSend [

	^ usesSuperSend == true
]

{ #category : 'testing' }
LLVMSistaDecoder >> usesThisContext [

	^ usesThisContext == true
]

{ #category : 'accessing' }
LLVMSistaDecoder >> writtenTemps [

	^ writtenTemps
]
