"
Pure-Smalltalk little-endian ELF64 relocatable object (`ET_REL`) reader for
Copy-and-Patch JIT stencil extraction (`x86_64` `EM_X86_64 = 62` and
`aarch64` `EM_AARCH64 = 183`).

Validates ELF64 header invariants, supports extended `SHN_XINDEX` section
counts (`e_shnum == 0`), `.shstrtab` index (`e_shstrndx == 0xFFFF`), and
`SHT_SYMTAB_SHNDX` symbol section tables, decodes `.symtab` + `.strtab`, and
parses `SHT_RELA` sections with signed 64-bit two's-complement `r_addend`.
"
Class {
	#name : 'LLVMElf64ObjectReader',
	#superclass : 'Object',
	#instVars : [
		'bytes',
		'eType',
		'eMachine',
		'sections',
		'symbols',
		'sectionRelocations'
	],
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'constants' }
LLVMElf64ObjectReader class >> emAArch64 [

	^ 183
]

{ #category : 'constants' }
LLVMElf64ObjectReader class >> emX8664 [

	^ 62
]

{ #category : 'constants' }
LLVMElf64ObjectReader class >> etRel [

	^ 1
]

{ #category : 'binary decoding' }
LLVMElf64ObjectReader class >> int32LEFrom: aByteArray at: zeroBasedOffset [

	| u |
	u := self uint32LEFrom: aByteArray at: zeroBasedOffset.
	^ u >= 16r80000000
		  ifTrue: [ u - 16r100000000 ]
		  ifFalse: [ u ]
]

{ #category : 'binary decoding' }
LLVMElf64ObjectReader class >> int64LEFrom: aByteArray at: zeroBasedOffset [

	| u |
	u := self uint64LEFrom: aByteArray at: zeroBasedOffset.
	^ u >= 16r8000000000000000
		  ifTrue: [ u - 16r10000000000000000 ]
		  ifFalse: [ u ]
]

{ #category : 'binary decoding' }
LLVMElf64ObjectReader class >> int8From: aByteArray at: zeroBasedOffset [

	| u |
	u := self uint8From: aByteArray at: zeroBasedOffset.
	^ u >= 128
		  ifTrue: [ u - 256 ]
		  ifFalse: [ u ]
]

{ #category : 'instance creation' }
LLVMElf64ObjectReader class >> on: aByteArray [

	^ self new parseBytes: aByteArray
]

{ #category : 'binary encoding' }
LLVMElf64ObjectReader class >> putUint32LE: anInteger into: aByteArray at: zeroBasedOffset [

	aByteArray
		at: zeroBasedOffset + 1 put: (anInteger bitAnd: 16rFF);
		at: zeroBasedOffset + 2 put: ((anInteger bitShift: -8) bitAnd: 16rFF);
		at: zeroBasedOffset + 3 put: ((anInteger bitShift: -16) bitAnd: 16rFF);
		at: zeroBasedOffset + 4 put: ((anInteger bitShift: -24) bitAnd: 16rFF)
]

{ #category : 'binary decoding' }
LLVMElf64ObjectReader class >> readCStringFrom: aByteArray at: zeroBasedOffset [

	| start idx limit |
	start := zeroBasedOffset + 1.
	limit := aByteArray size.
	(start < 1 or: [ start > limit ]) ifTrue: [
		self error: 'ELF64 string table offset out of bounds: ' , zeroBasedOffset printString ].
	idx := start.
	[ idx <= limit and: [ (aByteArray at: idx) ~= 0 ] ] whileTrue: [
		idx := idx + 1 ].
	idx > limit ifTrue: [
		self error: 'Unterminated C string in ELF64 string table at offset ' , zeroBasedOffset printString ].
	idx = start ifTrue: [ ^ '' ].
	^ (aByteArray copyFrom: start to: idx - 1) utf8Decoded
]

{ #category : 'constants' }
LLVMElf64ObjectReader class >> shnXindex [

	^ 16rFFFF
]

{ #category : 'constants' }
LLVMElf64ObjectReader class >> shtRela [

	^ 4
]

{ #category : 'constants' }
LLVMElf64ObjectReader class >> shtStrtab [

	^ 3
]

{ #category : 'constants' }
LLVMElf64ObjectReader class >> shtSymtab [

	^ 2
]

{ #category : 'constants' }
LLVMElf64ObjectReader class >> shtSymtabShndx [

	^ 18
]

{ #category : 'binary decoding' }
LLVMElf64ObjectReader class >> signExtend: anInteger bits: bitWidth [

	| sign |
	sign := 1 bitShift: bitWidth - 1.
	^ (anInteger bitXor: sign) - sign
]

{ #category : 'binary decoding' }
LLVMElf64ObjectReader class >> uint16LEFrom: aByteArray at: zeroBasedOffset [

	^ (aByteArray at: zeroBasedOffset + 1)
		  bitOr: ((aByteArray at: zeroBasedOffset + 2) bitShift: 8)
]

{ #category : 'binary decoding' }
LLVMElf64ObjectReader class >> uint32LEFrom: aByteArray at: zeroBasedOffset [

	^ ((aByteArray at: zeroBasedOffset + 1)
		   bitOr: ((aByteArray at: zeroBasedOffset + 2) bitShift: 8))
		  bitOr: (((aByteArray at: zeroBasedOffset + 3) bitShift: 16)
				   bitOr: ((aByteArray at: zeroBasedOffset + 4) bitShift: 24))
]

{ #category : 'binary decoding' }
LLVMElf64ObjectReader class >> uint64LEFrom: aByteArray at: zeroBasedOffset [

	| lo hi |
	lo := self uint32LEFrom: aByteArray at: zeroBasedOffset.
	hi := self uint32LEFrom: aByteArray at: zeroBasedOffset + 4.
	^ lo bitOr: (hi bitShift: 32)
]

{ #category : 'binary decoding' }
LLVMElf64ObjectReader class >> uint8From: aByteArray at: zeroBasedOffset [

	^ aByteArray at: zeroBasedOffset + 1
]

{ #category : 'accessing' }
LLVMElf64ObjectReader >> archName [

	eMachine = self class emX8664 ifTrue: [ ^ 'x86_64' ].
	eMachine = self class emAArch64 ifTrue: [ ^ 'aarch64' ].
	self error: 'Unsupported ELF64 e_machine: ' , eMachine printString
]

{ #category : 'accessing' }
LLVMElf64ObjectReader >> bytes [

	^ bytes
]

{ #category : 'accessing' }
LLVMElf64ObjectReader >> eMachine [

	^ eMachine
]

{ #category : 'accessing' }
LLVMElf64ObjectReader >> eType [

	^ eType
]

{ #category : 'parsing' }
LLVMElf64ObjectReader >> parseBytes: aByteArray [

	bytes := aByteArray asByteArray.
	self validateElfHeader.
	self parseSections.
	self parseSymbols.
	self parseRelocations.
	^ self
]

{ #category : 'parsing' }
LLVMElf64ObjectReader >> parseRelocations [

	sectionRelocations := Dictionary new.
	sections do: [ :sec |
		(sec at: #type) = self class shtRela ifTrue: [
			| targetSecIdx entSize secOff secSize count rels |
			targetSecIdx := sec at: #info.
			(targetSecIdx < 0 or: [ targetSecIdx >= sections size ]) ifTrue: [
				self error: 'ELF64 SHT_RELA target section index out of range: ' , targetSecIdx printString ].
			entSize := sec at: #entsize.
			entSize < 24 ifTrue: [
				self error: 'Invalid ELF64 SHT_RELA sh_entsize: ' , entSize printString ].
			secOff := sec at: #offset.
			secSize := sec at: #size.
			secOff + secSize > bytes size ifTrue: [
				self error: 'Truncated ELF64 SHT_RELA section data' ].
			count := secSize // entSize.
			rels := sectionRelocations
				        at: targetSecIdx
				        ifAbsentPut: [ OrderedCollection new: count ].
			0 to: count - 1 do: [ :i |
				| off rOffset rInfo rAddend symIdx rType symName |
				off := secOff + (i * entSize).
				rOffset := self class uint64LEFrom: bytes at: off.
				rInfo := self class uint64LEFrom: bytes at: off + 8.
				rAddend := self class int64LEFrom: bytes at: off + 16.
				symIdx := rInfo bitShift: -32.
				rType := rInfo bitAnd: 16rFFFFFFFF.
				(symIdx < 0 or: [ symIdx >= symbols size ]) ifTrue: [
					self error: 'ELF64 relocation symbol index out of range: ' , symIdx printString ].
				symName := (symbols at: symIdx + 1) at: #name.
				rels add: (Dictionary new
						 at: #offset put: rOffset;
						 at: #symIndex put: symIdx;
						 at: #type put: rType;
						 at: #addend put: rAddend;
						 at: #symbolName put: symName;
						 yourself) ] ] ]
]

{ #category : 'parsing' }
LLVMElf64ObjectReader >> parseSectionHeaderAt: off index: idx [

	| shName shType shFlags shOffset shSize shLink shInfo shEntSize |
	off + 64 > bytes size ifTrue: [
		self error: 'Truncated ELF64 section header table at offset ' , off printString ].
	shName := self class uint32LEFrom: bytes at: off.
	shType := self class uint32LEFrom: bytes at: off + 4.
	shFlags := self class uint64LEFrom: bytes at: off + 8.
	shOffset := self class uint64LEFrom: bytes at: off + 24.
	shSize := self class uint64LEFrom: bytes at: off + 32.
	shLink := self class uint32LEFrom: bytes at: off + 40.
	shInfo := self class uint32LEFrom: bytes at: off + 44.
	shEntSize := self class uint64LEFrom: bytes at: off + 56.
	^ Dictionary new
		  at: #idx put: idx;
		  at: #nameOff put: shName;
		  at: #type put: shType;
		  at: #flags put: shFlags;
		  at: #offset put: shOffset;
		  at: #size put: shSize;
		  at: #link put: shLink;
		  at: #info put: shInfo;
		  at: #entsize put: shEntSize;
		  yourself
]

{ #category : 'parsing' }
LLVMElf64ObjectReader >> parseSections [

	| shOff shEntSize rawShNum rawShStrNdx shNum shStrNdx sec0 shstrSec shstrOff shstrSize shstrtab |
	shOff := self class uint64LEFrom: bytes at: 40.
	shEntSize := self class uint16LEFrom: bytes at: 58.
	rawShNum := self class uint16LEFrom: bytes at: 60.
	rawShStrNdx := self class uint16LEFrom: bytes at: 62.
	shOff <= 0 ifTrue: [
		self error: 'Invalid ELF64 object: missing section header table (e_shoff=0)' ].
	shEntSize < 64 ifTrue: [
		self error: 'Invalid ELF64 section header entry size: ' , shEntSize printString ].
	sec0 := nil.
	(rawShNum = 0 or: [ rawShStrNdx = self class shnXindex ]) ifTrue: [
		sec0 := self parseSectionHeaderAt: shOff index: 0 ].
	shNum := rawShNum = 0
		         ifTrue: [ sec0 at: #size ]
		         ifFalse: [ rawShNum ].
	shNum <= 0 ifTrue: [
		self error: 'Invalid ELF64 object: empty section header table' ].
	shStrNdx := rawShStrNdx = self class shnXindex
		            ifTrue: [ sec0 at: #link ]
		            ifFalse: [ rawShStrNdx ].
	(shStrNdx < 0 or: [ shStrNdx >= shNum ]) ifTrue: [
		self error: 'Invalid ELF64 e_shstrndx: ' , shStrNdx printString ].
	sections := Array new: shNum.
	0 to: shNum - 1 do: [ :i |
		sections
			at: i + 1
			put: (self parseSectionHeaderAt: shOff + (i * shEntSize) index: i) ].
	shstrSec := sections at: shStrNdx + 1.
	shstrOff := shstrSec at: #offset.
	shstrSize := shstrSec at: #size.
	shstrOff + shstrSize > bytes size ifTrue: [
		self error: 'Truncated ELF64 .shstrtab section' ].
	shstrtab := bytes copyFrom: shstrOff + 1 to: shstrOff + shstrSize.
	sections do: [ :sec |
		sec
			at: #name
			put: (self class readCStringFrom: shstrtab at: (sec at: #nameOff)) ]
]

{ #category : 'parsing' }
LLVMElf64ObjectReader >> parseSymbols [

	| symtabSec symtabIdx strtabIdx strtabSec strtab symOff symSize entSize numSyms xindexSec |
	symtabSec := sections
		             detect: [ :s | (s at: #type) = self class shtSymtab ]
		             ifNone: [ self error: 'ELF64 object missing SHT_SYMTAB section' ].
	symtabIdx := symtabSec at: #idx.
	strtabIdx := symtabSec at: #link.
	(strtabIdx < 0 or: [ strtabIdx >= sections size ]) ifTrue: [
		self error: 'Invalid ELF64 SHT_SYMTAB linked string table index: ' , strtabIdx printString ].
	strtabSec := sections at: strtabIdx + 1.
	(strtabSec at: #type) = self class shtStrtab ifFalse: [
		self error: 'ELF64 SHT_SYMTAB sh_link does not reference an SHT_STRTAB section' ].
	(strtabSec at: #offset) + (strtabSec at: #size) > bytes size ifTrue: [
		self error: 'Truncated ELF64 SHT_STRTAB section' ].
	strtab := bytes
		          copyFrom: (strtabSec at: #offset) + 1
		          to: (strtabSec at: #offset) + (strtabSec at: #size).
	xindexSec := sections
		             detect: [ :s |
			             (s at: #type) = self class shtSymtabShndx
				             and: [ (s at: #link) = symtabIdx ] ]
		             ifNone: [ nil ].
	symOff := symtabSec at: #offset.
	symSize := symtabSec at: #size.
	entSize := symtabSec at: #entsize.
	entSize < 24 ifTrue: [
		self error: 'Invalid ELF64 SHT_SYMTAB sh_entsize: ' , entSize printString ].
	symOff + symSize > bytes size ifTrue: [
		self error: 'Truncated ELF64 SHT_SYMTAB section' ].
	numSyms := symSize // entSize.
	symbols := Array new: numSyms.
	0 to: numSyms - 1 do: [ :i |
		| off stName stInfo stOther stShndx stValue stSize resolvedShndx |
		off := symOff + (i * entSize).
		stName := self class uint32LEFrom: bytes at: off.
		stInfo := self class uint8From: bytes at: off + 4.
		stOther := self class uint8From: bytes at: off + 5.
		stShndx := self class uint16LEFrom: bytes at: off + 6.
		stValue := self class uint64LEFrom: bytes at: off + 8.
		stSize := self class uint64LEFrom: bytes at: off + 16.
		resolvedShndx := stShndx.
		stShndx = self class shnXindex ifTrue: [
			xindexSec ifNil: [
				self error: 'ELF64 symbol uses SHN_XINDEX without SHT_SYMTAB_SHNDX section' ].
			resolvedShndx := self class
				                 uint32LEFrom: bytes
				                 at: (xindexSec at: #offset) + (i * 4) ].
		symbols at: i + 1 put: (Dictionary new
				 at: #name put: (self class readCStringFrom: strtab at: stName);
				 at: #info put: stInfo;
				 at: #other put: stOther;
				 at: #shndx put: resolvedShndx;
				 at: #rawShndx put: stShndx;
				 at: #value put: stValue;
				 at: #size put: stSize;
				 yourself) ]
]

{ #category : 'accessing' }
LLVMElf64ObjectReader >> relocationsForSectionIndex: zeroBasedSectionIndex [

	^ sectionRelocations
		  at: zeroBasedSectionIndex
		  ifAbsent: [ #(  ) ]
]

{ #category : 'accessing' }
LLVMElf64ObjectReader >> sectionAtIndex: zeroBasedSectionIndex [

	(zeroBasedSectionIndex < 0 or: [ zeroBasedSectionIndex >= sections size ]) ifTrue: [
		self error: 'ELF64 section index out of bounds: ' , zeroBasedSectionIndex printString ].
	^ sections at: zeroBasedSectionIndex + 1
]

{ #category : 'accessing' }
LLVMElf64ObjectReader >> sectionBytesFor: sectionDict from: relOffset size: byteCount [

	| secOff secSize start end |
	secOff := sectionDict at: #offset.
	secSize := sectionDict at: #size.
	(relOffset < 0 or: [ byteCount < 0 or: [ relOffset + byteCount > secSize ] ]) ifTrue: [
		self error: 'Symbol range out of bounds in ELF64 section ' , (sectionDict at: #name) ].
	start := secOff + relOffset + 1.
	end := secOff + relOffset + byteCount.
	end > bytes size ifTrue: [
		self error: 'Truncated ELF64 section data in ' , (sectionDict at: #name) ].
	byteCount = 0 ifTrue: [ ^ #[  ] copy ].
	^ bytes copyFrom: start to: end
]

{ #category : 'accessing' }
LLVMElf64ObjectReader >> sections [

	^ sections
]

{ #category : 'accessing' }
LLVMElf64ObjectReader >> symbols [

	^ symbols
]

{ #category : 'validation' }
LLVMElf64ObjectReader >> validateElfHeader [

	bytes size < 64 ifTrue: [
		self error: 'Invalid ELF64 object: truncated header (' , bytes size printString , ' bytes)' ].
	((bytes at: 1) = 16r7F
		 and: [ (bytes at: 2) = 16r45
		 and: [ (bytes at: 3) = 16r4C
		 and: [ (bytes at: 4) = 16r46 ] ] ]) ifFalse: [
		self error: 'Invalid ELF64 magic: expected \x7fELF' ].
	(bytes at: 5) = 2 ifFalse: [
		self error: 'Unsupported ELF class: expected 64-bit ELF (EI_CLASS=2)' ].
	(bytes at: 6) = 1 ifFalse: [
		self error: 'Unsupported ELF endianness: expected little-endian ELF64 (EI_DATA=1)' ].
	eType := self class uint16LEFrom: bytes at: 16.
	eType = self class etRel ifFalse: [
		self error: 'Unsupported ELF type ' , eType printString , ': expected relocatable object (ET_REL=1)' ].
	eMachine := self class uint16LEFrom: bytes at: 18.
	(eMachine = self class emX8664 or: [ eMachine = self class emAArch64 ]) ifFalse: [
		self error: 'Unsupported ELF64 e_machine=' , eMachine printString
			, ' (expected 62 for x86_64 or 183 for aarch64)' ]
]
