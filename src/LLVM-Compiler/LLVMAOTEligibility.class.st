"
I inspect a `CompiledMethod` and report whether it is eligible for Pass 3 Offline Whole-Method AOT compilation (`LLVMAOTSliceLowering`).

```smalltalk
LLVMCompiler aotEligibilityFor: Integer >> #gcd:.
(LLVMCompiler aotEligibilityFor: SmallInteger >> #+) isEligible. ""false (primitive 1)""
```

My checks mirror `pharo-vm`'s Pass 3 AOT validator:
- Spur64 SistaV1 pure-Smalltalk method header (`primitive = 0`, 5-byte trailer, consistent bytecode start offset);
- bytecode length in `1..1024`;
- SistaV1 opcode and `extA` / `extB` extension whitelist;
- static CFG closure and stack-depth consistency (`0 <= depth <= 48`);
- runtime bailout advisory warnings (e.g. `thisContext` opcode 82, full closure allocation opcode 249);
- exact 64-bit FNV-1a content hash (`fnv1a_64(header_oop, bytecodes)`) used by Pass 3 AOT's runtime lookup table.
"
Class {
	#name : 'LLVMAOTEligibility',
	#superclass : 'Object',
	#instVars : [
		'method',
		'reasons',
		'warnings',
		'unsupportedOpcodes',
		'bytecodeSize',
		'maxStackDepth',
		'hasBackwardJump',
		'contentHash'
	],
	#category : 'LLVM-Compiler',
	#package : 'LLVM-Compiler'
}

{ #category : 'profile key' }
LLVMAOTEligibility class >> bytecodesOf: aCompiledMethod [

	| start end bytes |
	start := aCompiledMethod initialPC.
	end := aCompiledMethod endPC.
	end < start ifTrue: [ ^ ByteArray new ].
	bytes := ByteArray new: end - start + 1.
	start to: end do: [ :i | bytes at: i - start + 1 put: (aCompiledMethod at: i) ].
	^ bytes
]

{ #category : 'instance creation' }
LLVMAOTEligibility class >> check: aCompiledMethod [

	^ self new
		  analyze: aCompiledMethod;
		  yourself
]

{ #category : 'instance creation' }
LLVMAOTEligibility class >> checkBytecodes: aByteArray [
	"Validate a raw SistaV1 bytecode stream (length 1..1024, opcode/extension whitelist, CFG closure, stack depth 0..48) without requiring a live CompiledMethod"

	^ self new
		  analyzeBytecodes: aByteArray;
		  yourself
]

{ #category : 'profile key' }
LLVMAOTEligibility class >> derivedFieldsForHeaderOop: headerOop bytecodeSize: aSize [
	"Answer the fields of a profile entry that follow from its key, as associations. bc_start is relative to the object header, in bytes."

	^ {
		  ('num_args' -> ((headerOop bitShift: -27) bitAnd: 16rF)).
		  ('num_temps' -> ((headerOop bitShift: -21) bitAnd: 16r3F)).
		  ('num_literals' -> ((headerOop bitShift: -3) bitAnd: 16r7FFF)).
		  ('bc_start' -> ((headerOop bitAnd: 16r3FFF8) + 16)).
		  ('bc_len' -> aSize) }
]

{ #category : 'constants' }
LLVMAOTEligibility class >> fnv1a64ForHeaderOop: headerOop bytecodes: aByteArray [
	"Exact 64-bit FNV-1a key used by pharo-vm Pass 3 AOT"

	| h prime mask bcLen |
	h := 16rCBF29CE484222325.
	prime := 16r100000001B3.
	mask := 16rFFFFFFFFFFFFFFFF.
	0 to: 7 do: [ :i |
		| b |
		b := (headerOop bitShift: i * -8) bitAnd: 16rFF.
		h := ((h bitXor: b) * prime) bitAnd: mask ].
	bcLen := aByteArray size.
	0 to: 3 do: [ :i |
		| b |
		b := (bcLen bitShift: i * -8) bitAnd: 16rFF.
		h := ((h bitXor: b) * prime) bitAnd: mask ].
	aByteArray do: [ :b |
		h := ((h bitXor: b) * prime) bitAnd: mask ].
	^ h
]

{ #category : 'profile key' }
LLVMAOTEligibility class >> headerOopForMethod: aCompiledMethod [
	"The tagged method header as the VM keeps it. The VM sets the sign bit, which headers of recent images do not have."

	^ ((aCompiledMethod header bitShift: 3) bitAnd: 16rFFFFFFFFFFFFFFFF) bitOr: 16r8000000000000001
]

{ #category : 'profile key' }
LLVMAOTEligibility class >> hex64: anInteger [

	^ '0x' , (anInteger printStringBase: 16 length: 16 padded: true) asLowercase
]

{ #category : 'profile key' }
LLVMAOTEligibility class >> hexDigitValue: aCharacter [

	"Answer -1 if aCharacter is not one of 0-9, a-f and A-F"

	| cp |
	cp := aCharacter codePoint.
	(cp >= 48 and: [ cp <= 57 ]) ifTrue: [ ^ cp - 48 ].
	(cp >= 65 and: [ cp <= 70 ]) ifTrue: [ ^ cp - 55 ].
	(cp >= 97 and: [ cp <= 102 ]) ifTrue: [ ^ cp - 87 ].
	^ -1
]

{ #category : 'constants' }
LLVMAOTEligibility class >> maxBytecodeLength [

	^ 1024
]

{ #category : 'constants' }
LLVMAOTEligibility class >> maxStackDepthLimit [

	^ 48
]

{ #category : 'constants' }
LLVMAOTEligibility class >> opcodeNameFor: anOpcode [

	anOpcode = 93 ifTrue: [ ^ 'returnNilFromBlock' ].
	anOpcode = 94 ifTrue: [ ^ 'returnTopFromBlock' ].
	anOpcode = 241 ifTrue: [ ^ 'popIntoLiteralVariable' ].
	anOpcode = 244 ifTrue: [ ^ 'storeIntoLiteralVariable' ].
	anOpcode = 248 ifTrue: [ ^ 'callPrimitive' ].
	anOpcode = 250 ifTrue: [ ^ 'pushClosureCopy' ].
	^ 'opcode ' , anOpcode asString
]

{ #category : 'constants' }
LLVMAOTEligibility class >> specialSelectorArgCounts [
	"Argument counts for SistaV1 special selector sends (opcodes 96..127)"

	^ #( 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 2 0 0 1 0 1 0 1 0 1 1 0 1 0 0 )
]

{ #category : 'constants' }
LLVMAOTEligibility class >> supportedExtAOpcodes [
	"Opcodes that accept extA"

	^ #( 226 227 228 234 240 243 )
]

{ #category : 'constants' }
LLVMAOTEligibility class >> supportedExtBOpcodes [
	"Opcodes that accept extB (op 234 requires extB in 0..31)"

	^ #( 232 233 234 237 238 239 )
]

{ #category : 'constants' }
LLVMAOTEligibility class >> supportedOpcodes [
	"SistaV1 opcodes that LLVMAOTSliceLowering supports"

	| set |
	set := Set new.
	0 to: 83 do: [ :op | set add: op ].
	88 to: 92 do: [ :op | set add: op ].
	set add: 95.
	96 to: 216 do: [ :op | set add: op ].
	#( 226 227 228 229 231 232 233 234 235 237 238 239 240 242 243 245 249 251 252 253 )
		do: [ :op | set add: op ].
	^ set
]

{ #category : 'profile key' }
LLVMAOTEligibility class >> uint64From: aValue ifInvalid: aBlock [

	"Answer the integer aValue, or the one that the hex string aValue stands for (see hex64:)"

	| val |
	aValue isInteger ifTrue: [
		(aValue >= 0 and: [ aValue <= 16rFFFFFFFFFFFFFFFF ]) ifTrue: [
			^ aValue ].
		^ aBlock value ].
	aValue isString ifFalse: [ ^ aBlock value ].
	(aValue size >= 3 and: [
		 (aValue at: 1) = $0 and: [
			 (aValue at: 2) = $x or: [ (aValue at: 2) = $X ] ] ])
		ifFalse: [ ^ aBlock value ].
	val := 0.
	3 to: aValue size do: [ :i |
		| d |
		d := self hexDigitValue: (aValue at: i).
		d < 0 ifTrue: [ ^ aBlock value ].
		val := (val bitShift: 4) + d.
		val > 16rFFFFFFFFFFFFFFFF ifTrue: [ ^ aBlock value ] ].
	^ val
]

{ #category : 'analyzing' }
LLVMAOTEligibility >> analyze: aCompiledMethod [

	| headerOop bcStart bytecodes insns |
	method := aCompiledMethod.
	reasons := OrderedCollection new.
	warnings := OrderedCollection new.
	unsupportedOpcodes := OrderedCollection new.
	hasBackwardJump := false.
	maxStackDepth := nil.
	contentHash := nil.
	bytecodeSize := 0.

	(aCompiledMethod isCompiledMethod) ifFalse: [
		reasons add: 'Not a CompiledMethod'.
		^ self ].

	bytecodeSize := (aCompiledMethod endPC - aCompiledMethod initialPC + 1) max: 0.
	headerOop := self class headerOopForMethod: aCompiledMethod.
	bytecodes := self class bytecodesOf: aCompiledMethod.
	contentHash := self computeFNV1a64ForHeaderOop: headerOop bytecodes: bytecodes.

	(aCompiledMethod primitive ~= 0 or: [ (headerOop bitAnd: 16r80000) ~= 0 ]) ifTrue: [
		reasons add: (aCompiledMethod isQuick
				 ifTrue: [
					 'Quick primitive ' , aCompiledMethod primitive asString
					 , ' (handled inline by Pass 3 AOT caller dispatch, not compiled standalone)' ]
				 ifFalse: [
					 'Method has primitive ' , aCompiledMethod primitive asString
					 , ' (Pass 3 AOT compiles pure Smalltalk methods only)' ]) ].

	(aCompiledMethod basicSize - aCompiledMethod endPC) ~= 5 ifTrue: [
		reasons add:
			'Unexpected method trailer size '
			, (aCompiledMethod basicSize - aCompiledMethod endPC) asString
			, ' (expected 5 bytes)' ].

	bcStart := (headerOop bitAnd: 16r3FFF8) + 16.
	bcStart ~= (aCompiledMethod initialPC + 7) ifTrue: [
		reasons add: 'Method header bytecode offset does not match initialPC' ].

	"Only decode bytecodes for pure SistaV1 methods so primitives/non-SistaV1 do not produce noisy secondary errors"
	aCompiledMethod primitive ~= 0 ifTrue: [ ^ self ].

	(bytecodeSize < 1 or: [ bytecodeSize > self class maxBytecodeLength ]) ifTrue: [
		reasons add:
			'Bytecode length ' , bytecodeSize asString
			, ' outside Pass 3 AOT limit 1..' , self class maxBytecodeLength asString.
		^ self ].

	insns := self decodeBytecodes: bytecodes.
	insns ifNil: [ ^ self ].
	reasons isEmpty ifTrue: [
		self verifyStackAndCFG: insns bytecodeLength: bytecodes size ]
]

{ #category : 'analyzing' }
LLVMAOTEligibility >> analyzeBytecodes: aByteArray [
	"Validate a raw SistaV1 bytecode stream directly (matching the former Python reference decode_and_validate_sistav1)"

	| insns |
	method := nil.
	reasons := OrderedCollection new.
	warnings := OrderedCollection new.
	unsupportedOpcodes := OrderedCollection new.
	hasBackwardJump := false.
	maxStackDepth := nil.
	contentHash := nil.
	bytecodeSize := aByteArray size.

	(bytecodeSize < 1 or: [ bytecodeSize > self class maxBytecodeLength ]) ifTrue: [
		reasons add:
			'Bytecode length ' , bytecodeSize asString
			, ' outside Pass 3 AOT limit 1..' , self class maxBytecodeLength asString.
		^ self ].

	insns := self decodeBytecodes: aByteArray.
	insns ifNil: [ ^ self ].
	reasons isEmpty ifTrue: [
		self verifyStackAndCFG: insns bytecodeLength: bytecodeSize ]
]

{ #category : 'accessing' }
LLVMAOTEligibility >> bytecodeSize [

	^ bytecodeSize
]

{ #category : 'private' }
LLVMAOTEligibility >> computeFNV1a64ForHeaderOop: headerOop bytecodes: aByteArray [
	"Exact 64-bit FNV-1a key used by pharo-vm Pass 3 AOT"

	^ self class fnv1a64ForHeaderOop: headerOop bytecodes: aByteArray
]

{ #category : 'initialization' }
LLVMAOTEligibility >> initialize [

	super initialize.
	reasons := OrderedCollection new.
	warnings := OrderedCollection new.
	unsupportedOpcodes := OrderedCollection new.
	hasBackwardJump := false.
	bytecodeSize := 0
]

{ #category : 'accessing' }
LLVMAOTEligibility >> contentHash [
	"Answer the 64-bit FNV-1a content hash matching pharo-vm Pass 3 AOT"

	^ contentHash
]

{ #category : 'accessing' }
LLVMAOTEligibility >> contentHashHex [

	contentHash ifNil: [ ^ nil ].
	^ self class hex64: contentHash
]

{ #category : 'private' }
LLVMAOTEligibility >> decodeBytecodes: aByteArray [

	| n pc insns supported extAOps extBOps |
	n := aByteArray size.
	insns := Dictionary new.
	supported := self class supportedOpcodes.
	extAOps := self class supportedExtAOpcodes.
	extBOps := self class supportedExtBOpcodes.
	pc := 0.
	[ pc < n ] whileTrue: [
		| startPC extA extB hasExtA hasExtB op blen rawArgs |
		startPC := pc.
		extA := 0.
		extB := 0.
		hasExtA := false.
		hasExtB := false.
		[ pc < n and: [ (aByteArray at: pc + 1) = 224 or: [ (aByteArray at: pc + 1) = 225 ] ] ]
			whileTrue: [
				| b0 b1 |
				pc + 1 >= n ifTrue: [
					reasons add: 'Truncated extension prefix at pc ' , pc asString.
					^ nil ].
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
			reasons add: 'Dangling extension prefix at end of bytecode'.
			^ nil ].
		op := aByteArray at: pc + 1.
		op < 224
			ifTrue: [
				blen := (pc - startPC) + 1.
				rawArgs := #(  ) ]
			ifFalse: [
				op < 248
					ifTrue: [
						pc + 1 >= n ifTrue: [
							reasons add: 'Truncated 2-byte instruction at pc ' , startPC asString.
							^ nil ].
						blen := (pc - startPC) + 2.
						rawArgs := { aByteArray at: pc + 2 } ]
					ifFalse: [
						pc + 2 >= n ifTrue: [
							reasons add: 'Truncated 3-byte instruction at pc ' , startPC asString.
							^ nil ].
						blen := (pc - startPC) + 3.
						rawArgs := { aByteArray at: pc + 2. aByteArray at: pc + 3 } ] ].

		(supported includes: op) ifFalse: [
			(unsupportedOpcodes includes: op) ifFalse: [ unsupportedOpcodes add: op ].
			reasons add:
				'Unsupported SistaV1 opcode ' , op asString , ' ('
				, (self class opcodeNameFor: op) , ') at pc ' , startPC asString ].
		(hasExtA and: [ (extAOps includes: op) not ]) ifTrue: [
			reasons add:
				'Unsupported extA prefix on opcode ' , op asString , ' at pc ' , startPC asString ].
		(hasExtB and: [ (extBOps includes: op) not ]) ifTrue: [
			reasons add:
				'Unsupported extB prefix on opcode ' , op asString , ' at pc ' , startPC asString ].
		(hasExtB and: [ op = 234 and: [ (extB between: 0 and: 31) not ] ]) ifTrue: [
			reasons add:
				'Unsupported extB value ' , extB asString , ' on opcode 234 (expected 0..31) at pc '
				, startPC asString ].

		insns
			at: startPC
			put: { op. blen. extA. extB. hasExtA. hasExtB. startPC + blen. rawArgs }.
		pc := startPC + blen ].
	^ insns
]

{ #category : 'testing' }
LLVMAOTEligibility >> hasBackwardJump [

	^ hasBackwardJump
]

{ #category : 'testing' }
LLVMAOTEligibility >> hasWarnings [

	^ warnings isNotEmpty
]

{ #category : 'testing' }
LLVMAOTEligibility >> isEligible [

	^ reasons isEmpty
]

{ #category : 'accessing' }
LLVMAOTEligibility >> maxStackDepth [

	^ maxStackDepth
]

{ #category : 'accessing' }
LLVMAOTEligibility >> method [

	^ method
]

{ #category : 'printing' }
LLVMAOTEligibility >> printOn: aStream [

	super printOn: aStream.
	aStream nextPut: $(.
	method ifNotNil: [
		aStream print: method.
		aStream space ].
	self isEligible
		ifTrue: [
			aStream
				nextPutAll: 'eligible, ';
				print: bytecodeSize;
				nextPutAll: ' bytes, maxStack=';
				print: maxStackDepth.
			hasBackwardJump ifTrue: [ aStream nextPutAll: ', loop' ].
			warnings isNotEmpty ifTrue: [
				aStream
					nextPutAll: ', ';
					print: warnings size;
					nextPutAll: ' warning(s)' ] ]
		ifFalse: [
			aStream nextPutAll: 'ineligible: '.
			reasons
				do: [ :r | aStream nextPutAll: r ]
				separatedBy: [ aStream nextPutAll: '; ' ] ].
	aStream nextPut: $)
]

{ #category : 'accessing' }
LLVMAOTEligibility >> reasons [

	^ reasons copy
]

{ #category : 'accessing' }
LLVMAOTEligibility >> unsupportedOpcodes [

	^ unsupportedOpcodes copy
]

{ #category : 'private' }
LLVMAOTEligibility >> verifyStackAndCFG: insns bytecodeLength: bcLen [

	| specialNArgs depthAt work maxDepth seenThisContext seenFullClosure |
	specialNArgs := self class specialSelectorArgCounts.
	depthAt := Dictionary new.
	depthAt at: 0 put: 0.
	work := OrderedCollection with: 0.
	maxDepth := 0.
	seenThisContext := false.
	seenFullClosure := false.

	[ work isNotEmpty ] whileTrue: [
		| cur ins op extB hasExtB nxt rargs d dOut succs |
		cur := work removeLast.
		ins := insns at: cur ifAbsent: [
			       reasons add: 'Invalid jump target pc ' , cur asString.
			       ^ self ].
		op := ins at: 1.
		extB := ins at: 4.
		hasExtB := ins at: 6.
		nxt := ins at: 7.
		rargs := ins at: 8.
		d := depthAt at: cur.
		op = 82 ifTrue: [ seenThisContext := true ].
		op = 249 ifTrue: [ seenFullClosure := true ].

		dOut := nil.
		succs := #(  ).

		(op between: 0 and: 83) ifTrue: [
			dOut := d + 1.
			succs := { nxt } ].
		(op between: 88 and: 91) ifTrue: [
			dOut := d.
			succs := #(  ) ].
		op = 92 ifTrue: [
			d < 1 ifTrue: [
				reasons add: 'Stack underflow on returnTop at pc ' , cur asString.
				^ self ].
			dOut := d - 1.
			succs := #(  ) ].
		op = 95 ifTrue: [
			dOut := d.
			succs := { nxt } ].
		(op between: 96 and: 127) ifTrue: [
			| na |
			na := specialNArgs at: op - 95.
			d < (na + 1) ifTrue: [
				reasons add: 'Stack underflow on special send opcode ' , op asString , ' at pc ' , cur asString.
				^ self ].
			dOut := d - na.
			succs := { nxt } ].
		(op between: 128 and: 143) ifTrue: [
			d < 1 ifTrue: [
				reasons add: 'Stack underflow on send0 at pc ' , cur asString.
				^ self ].
			dOut := d.
			succs := { nxt } ].
		(op between: 144 and: 159) ifTrue: [
			d < 2 ifTrue: [
				reasons add: 'Stack underflow on send1 at pc ' , cur asString.
				^ self ].
			dOut := d - 1.
			succs := { nxt } ].
		(op between: 160 and: 175) ifTrue: [
			d < 3 ifTrue: [
				reasons add: 'Stack underflow on send2 at pc ' , cur asString.
				^ self ].
			dOut := d - 2.
			succs := { nxt } ].
		(op between: 176 and: 183) ifTrue: [
			dOut := d.
			succs := { nxt + (op bitAnd: 7) + 1 } ].
		(op between: 184 and: 199) ifTrue: [
			d < 1 ifTrue: [
				reasons add: 'Stack underflow on short conditional jump at pc ' , cur asString.
				^ self ].
			dOut := d - 1.
			succs := { nxt. nxt + (op bitAnd: 7) + 1 } ].
		(op between: 200 and: 216) ifTrue: [
			d < 1 ifTrue: [
				reasons add: 'Stack underflow on pop/store opcode ' , op asString , ' at pc ' , cur asString.
				^ self ].
			dOut := d - 1.
			succs := { nxt } ].
		(#( 226 227 228 229 232 233 251 ) includes: op) ifTrue: [
			dOut := d + 1.
			succs := { nxt } ].
		op = 231 ifTrue: [
			| nArr k |
			nArr := rargs first.
			k := nArr bitAnd: 127.
			nArr > 127
				ifTrue: [
					d < k ifTrue: [
						reasons add: 'Stack underflow on pushNewArray at pc ' , cur asString.
						^ self ].
					dOut := d - k + 1 ]
				ifFalse: [ dOut := d + 1 ].
			succs := { nxt } ].
		(op = 234 or: [ op = 235 ]) ifTrue: [
			| b na |
			(hasExtB and: [ extB < 0 ]) ifTrue: [
				reasons add: 'Negative extB on extended send at pc ' , cur asString.
				^ self ].
			(op = 234 and: [ hasExtB and: [ extB > 31 ] ]) ifTrue: [
				reasons add:
					'Unsupported extB value ' , extB asString
					, ' on extended send 234 (expected 0..31) at pc ' , cur asString.
				^ self ].
			(op = 235 and: [ hasExtB and: [ extB >= 64 ] ]) ifTrue: [
				reasons add: 'Unsupported directedSuperclassSend at pc ' , cur asString.
				^ self ].
			b := rargs first.
			na := (b bitAnd: 7) + (hasExtB ifTrue: [ extB bitShift: 3 ] ifFalse: [ 0 ]).
			d < (na + 1) ifTrue: [
				reasons add: 'Stack underflow on extended send at pc ' , cur asString.
				^ self ].
			dOut := d - na.
			succs := { nxt } ].
		op = 237 ifTrue: [
			| off |
			off := rargs first + (hasExtB ifTrue: [ extB bitShift: 8 ] ifFalse: [ 0 ]).
			off < 0 ifTrue: [ hasBackwardJump := true ].
			dOut := d.
			succs := { nxt + off } ].
		(op = 238 or: [ op = 239 ]) ifTrue: [
			| off |
			d < 1 ifTrue: [
				reasons add: 'Stack underflow on extended conditional jump at pc ' , cur asString.
				^ self ].
			off := rargs first + (hasExtB ifTrue: [ extB bitShift: 8 ] ifFalse: [ 0 ]).
			off < 0 ifTrue: [ hasBackwardJump := true ].
			dOut := d - 1.
			succs := { nxt. nxt + off } ].
		(#( 240 242 253 ) includes: op) ifTrue: [
			d < 1 ifTrue: [
				reasons add: 'Stack underflow on popStore opcode ' , op asString , ' at pc ' , cur asString.
				^ self ].
			dOut := d - 1.
			succs := { nxt } ].
		(#( 243 245 252 ) includes: op) ifTrue: [
			d < 1 ifTrue: [
				reasons add: 'Stack underflow on store opcode ' , op asString , ' at pc ' , cur asString.
				^ self ].
			dOut := d.
			succs := { nxt } ].
		op = 249 ifTrue: [
			| b2 nc popN |
			b2 := rargs second.
			nc := b2 bitAnd: 63.
			popN := nc + ((b2 bitAnd: 128) ~= 0 ifTrue: [ 1 ] ifFalse: [ 0 ]).
			d < popN ifTrue: [
				reasons add: 'Stack underflow on pushFullClosure at pc ' , cur asString.
				^ self ].
			dOut := d - popN + 1.
			succs := { nxt } ].

		dOut ifNil: [
			reasons add: 'Unhandled opcode ' , op asString , ' during stack verification at pc ' , cur asString.
			^ self ].
		maxDepth := (maxDepth max: d) max: dOut.
		dOut > self class maxStackDepthLimit ifTrue: [
			reasons add:
				'Static stack depth ' , dOut asString , ' exceeds Pass 3 AOT limit of '
				, self class maxStackDepthLimit asString.
			^ self ].
		succs do: [ :s |
			(s < 0 or: [ s >= bcLen ]) ifTrue: [
				reasons add:
					'Out-of-bounds jump target ' , s asString , ' (bytecode length ' , bcLen asString , ')'.
				^ self ].
			(depthAt includesKey: s)
				ifTrue: [
					(depthAt at: s) ~= dOut ifTrue: [
						reasons add:
							'Stack depth mismatch at pc ' , s asString , ': '
							, (depthAt at: s) asString , ' vs ' , dOut asString.
						^ self ] ]
				ifFalse: [
					depthAt at: s put: dOut.
					work add: s ] ] ].

	maxStackDepth := maxDepth.
	seenThisContext ifTrue: [
		warnings add:
			'Uses thisContext (opcode 82): AOT-eligible, but bails out to Pass 1 at runtime when executed' ].
	seenFullClosure ifTrue: [
		warnings add:
			'Allocates full closure (opcode 249): capturing closures may marry the frame and bail out if non-clean' ]
]

{ #category : 'accessing' }
LLVMAOTEligibility >> warnings [

	^ warnings copy
]
