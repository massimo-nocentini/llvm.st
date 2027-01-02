"
Self-contained SUnit test suite for `LLVMElf64ObjectReader` and
`LLVMElf64StencilExtractor` using synthetic in-memory ELF64 `ET_REL`
`ByteArray` fixtures for both `EM_X86_64` (62) and `EM_AARCH64` (183).
"
Class {
	#name : 'LLVMElf64StencilExtractorTest',
	#superclass : 'TestCase',
	#category : 'LLVM-VMBackend-Tests',
	#package : 'LLVM-VMBackend-Tests'
}

{ #category : 'private - elf64 builder' }
LLVMElf64StencilExtractorTest >> appendInt64LE: anInteger to: stream [

	| u |
	u := anInteger < 0
		     ifTrue: [ anInteger + 16r10000000000000000 ]
		     ifFalse: [ anInteger ].
	self appendUint64LE: u to: stream
]

{ #category : 'private - elf64 builder' }
LLVMElf64StencilExtractorTest >> appendSectionHeaderNameOff: nameOff type: shType flags: shFlags offset: shOffset size: shSize link: shLink info: shInfo entsize: shEntsize to: stream [

	self
		appendUint32LE: nameOff to: stream;
		appendUint32LE: shType to: stream;
		appendUint64LE: shFlags to: stream;
		appendUint64LE: 0 to: stream;
		appendUint64LE: shOffset to: stream;
		appendUint64LE: shSize to: stream;
		appendUint32LE: shLink to: stream;
		appendUint32LE: shInfo to: stream;
		appendUint64LE: 1 to: stream;
		appendUint64LE: shEntsize to: stream
]

{ #category : 'private - elf64 builder' }
LLVMElf64StencilExtractorTest >> appendSymbolNameOff: nameOff info: stInfo shndx: stShndx value: stValue size: stSize to: stream [

	self appendUint32LE: nameOff to: stream.
	stream
		nextPut: (stInfo bitAnd: 16rFF);
		nextPut: 0.
	self
		appendUint16LE: stShndx to: stream;
		appendUint64LE: stValue to: stream;
		appendUint64LE: stSize to: stream
]

{ #category : 'private - elf64 builder' }
LLVMElf64StencilExtractorTest >> appendUint16LE: anInteger to: stream [

	stream
		nextPut: (anInteger bitAnd: 16rFF);
		nextPut: ((anInteger bitShift: -8) bitAnd: 16rFF)
]

{ #category : 'private - elf64 builder' }
LLVMElf64StencilExtractorTest >> appendUint32LE: anInteger to: stream [

	stream
		nextPut: (anInteger bitAnd: 16rFF);
		nextPut: ((anInteger bitShift: -8) bitAnd: 16rFF);
		nextPut: ((anInteger bitShift: -16) bitAnd: 16rFF);
		nextPut: ((anInteger bitShift: -24) bitAnd: 16rFF)
]

{ #category : 'private - elf64 builder' }
LLVMElf64StencilExtractorTest >> appendUint64LE: anInteger to: stream [

	self
		appendUint32LE: (anInteger bitAnd: 16rFFFFFFFF) to: stream;
		appendUint32LE: ((anInteger bitShift: -32) bitAnd: 16rFFFFFFFF)
		to: stream
]

{ #category : 'private - assertions' }
LLVMElf64StencilExtractorTest >> assertErrorSubstring: expectedSubstring in: aBlock [

	self
		should: [
			[ aBlock value ]
				on: Error
				do: [ :ex |
					self
						assert: (ex messageText includesSubstring: expectedSubstring)
						description: 'Expected Error containing ''' , expectedSubstring
							, ''', got: ' , ex messageText asString.
					ex pass ] ]
		raise: Error
]

{ #category : 'private - elf64 builder' }
LLVMElf64StencilExtractorTest >> buildA64ElfNamed: stencilName words: wordArray [

	| code |
	code := ByteArray new: wordArray size * 4.
	wordArray withIndexDo: [ :w :idx1 |
		LLVMElf64ObjectReader
			putUint32LE: w
			into: code
			at: (idx1 - 1) * 4 ].
	^ self
		  buildElf64Machine: 183
		  stencils: { (Dictionary new
				   at: #name put: stencilName;
				   at: #code put: code;
				   yourself) }
]

{ #category : 'private - elf64 builder' }
LLVMElf64StencilExtractorTest >> buildElf64Machine: eMachine stencils: stencilSpecs [

	^ self
		  buildElf64Machine: eMachine
		  stencils: stencilSpecs
		  eType: 1
		  eiClass: 2
		  eiData: 1
		  magic: #[ 16r7F 16r45 16r4C 16r46 ]
		  useExtendedShnum: false
]

{ #category : 'private - elf64 builder' }
LLVMElf64StencilExtractorTest >> buildElf64Machine: eMachine stencils: stencilSpecs eType: eType eiClass: eiClass eiData: eiData magic: magicBytes useExtendedShnum: useExt [
	"Construct a self-contained relocatable ELF64 ByteArray in memory."

	| shstrStream shstrOffsets strStream strOffsets symIndices symShndxs symStream secDefs bodyStream shoff numSecs shstrSecIdx strSecIdx symSecIdx hdrShnum hdrShstr |
	shstrStream := WriteStream on: ByteArray new.
	shstrStream nextPut: 0.
	shstrOffsets := Dictionary new.
	shstrOffsets at: '' put: 0.

	strStream := WriteStream on: ByteArray new.
	strStream nextPut: 0.
	strOffsets := Dictionary new.
	strOffsets at: '' put: 0.

	symIndices := Dictionary new.
	symShndxs := OrderedCollection new.
	symStream := WriteStream on: ByteArray new.
	"Symbol 0: STN_UNDEF"
	symShndxs add: 0.
	self
		appendSymbolNameOff: 0
		info: 0
		shndx: 0
		value: 0
		size: 0
		to: symStream.

	secDefs := OrderedCollection new.

	"1..N: .text.stencil_* sections + defined STT_FUNC symbols"
	stencilSpecs withIndexDo: [ :spec :idx1 |
		| stName secName code nameOff symOff rawSymShndx |
		stName := spec at: #name.
		secName := spec at: #sectionName ifAbsent: [ '.text.' , stName ].
		code := (spec at: #code) asByteArray.
		nameOff := self
			           internString: secName
			           into: shstrStream
			           offsets: shstrOffsets.
		secDefs add: (Dictionary new
				 at: #nameOff put: nameOff;
				 at: #type put: 1;
				 at: #flags put: 6;
				 at: #bytes put: code;
				 at: #link put: 0;
				 at: #info put: 0;
				 at: #entsize put: 0;
				 yourself).
		symOff := self
			          internString: stName
			          into: strStream
			          offsets: strOffsets.
		symIndices at: stName put: idx1.
		symShndxs add: idx1.
		rawSymShndx := useExt
			               ifTrue: [ 16rFFFF ]
			               ifFalse: [ idx1 ].
		self
			appendSymbolNameOff: symOff
			info: 16r12
			shndx: rawSymShndx
			value: 0
			size: code size
			to: symStream ].

	"Intern all referenced external hole symbols into .symtab as SHN_UNDEF"
	stencilSpecs do: [ :spec |
		(spec at: #relocs ifAbsent: [ #(  ) ]) do: [ :rel |
			| symName |
			symName := rel at: #symbol.
			(symIndices includesKey: symName) ifFalse: [
				| symOff nextIdx |
				symOff := self
					          internString: symName
					          into: strStream
					          offsets: strOffsets.
				nextIdx := symIndices size + 1.
				symIndices at: symName put: nextIdx.
				symShndxs add: 0.
				self
					appendSymbolNameOff: symOff
					info: 16r10
					shndx: 0
					value: 0
					size: 0
					to: symStream ] ] ].

	strSecIdx := secDefs size + 1.
	secDefs add: (Dictionary new
			 at: #nameOff put: (self
					  internString: '.strtab'
					  into: shstrStream
					  offsets: shstrOffsets);
			 at: #type put: 3;
			 at: #flags put: 0;
			 at: #bytes put: strStream contents;
			 at: #link put: 0;
			 at: #info put: 0;
			 at: #entsize put: 0;
			 yourself).

	symSecIdx := secDefs size + 1.
	secDefs add: (Dictionary new
			 at: #nameOff put: (self
					  internString: '.symtab'
					  into: shstrStream
					  offsets: shstrOffsets);
			 at: #type put: 2;
			 at: #flags put: 0;
			 at: #bytes put: symStream contents;
			 at: #link put: strSecIdx;
			 at: #info put: 1;
			 at: #entsize put: 24;
			 yourself).

	useExt ifTrue: [
		| shndxStream |
		shndxStream := WriteStream on: ByteArray new.
		symShndxs do: [ :idx | self appendUint32LE: idx to: shndxStream ].
		secDefs add: (Dictionary new
				 at: #nameOff put: (self
						  internString: '.symtab_shndx'
						  into: shstrStream
						  offsets: shstrOffsets);
				 at: #type put: 18;
				 at: #flags put: 0;
				 at: #bytes put: shndxStream contents;
				 at: #link put: symSecIdx;
				 at: #info put: 0;
				 at: #entsize put: 4;
				 yourself) ].

	"SHT_RELA sections for stencils with relocations"
	stencilSpecs withIndexDo: [ :spec :idx1 |
		| rels |
		rels := spec at: #relocs ifAbsent: [ #(  ) ].
		rels ifNotEmpty: [
			| relaStream secName |
			relaStream := WriteStream on: ByteArray new.
			rels do: [ :rel |
				| rOff symIdx rType rInfo rAddend |
				rOff := rel at: #offset.
				symIdx := symIndices at: (rel at: #symbol).
				rType := rel at: #type.
				rInfo := (symIdx bitShift: 32) bitOr:
					         (rType bitAnd: 16rFFFFFFFF).
				rAddend := rel at: #addend ifAbsent: [ 0 ].
				self
					appendUint64LE: rOff to: relaStream;
					appendUint64LE: rInfo to: relaStream;
					appendInt64LE: rAddend to: relaStream ].
			secName := '.rela'
			           ,
			           (spec
				            at: #sectionName
				            ifAbsent: [ '.text.' , (spec at: #name) ]).
			secDefs add: (Dictionary new
					 at: #nameOff put: (self
							  internString: secName
							  into: shstrStream
							  offsets: shstrOffsets);
					 at: #type put: 4;
					 at: #flags put: 16r40;
					 at: #bytes put: relaStream contents;
					 at: #link put: symSecIdx;
					 at: #info put: idx1;
					 at: #entsize put: 24;
					 yourself) ] ].

	shstrSecIdx := secDefs size + 1.
	self
		internString: '.shstrtab'
		into: shstrStream
		offsets: shstrOffsets.
	secDefs add: (Dictionary new
			 at: #nameOff put: (shstrOffsets at: '.shstrtab');
			 at: #type put: 3;
			 at: #flags put: 0;
			 at: #bytes put: shstrStream contents;
			 at: #link put: 0;
			 at: #info put: 0;
			 at: #entsize put: 0;
			 yourself).

	numSecs := secDefs size + 1.
	bodyStream := WriteStream on: ByteArray new.
	secDefs do: [ :sd |
		| payload |
		payload := sd at: #bytes.
		sd at: #offset put: 64 + bodyStream position.
		sd at: #size put: payload size.
		bodyStream nextPutAll: payload ].
	shoff := 64 + bodyStream position.

	hdrShnum := useExt
		            ifTrue: [ 0 ]
		            ifFalse: [ numSecs ].
	hdrShstr := useExt
		            ifTrue: [ 16rFFFF ]
		            ifFalse: [ shstrSecIdx ].

	^ ByteArray streamContents: [ :out |
		  out
			  nextPutAll: (magicBytes first: 4);
			  nextPut: eiClass;
			  nextPut: eiData;
			  nextPut: 1.
		  9 timesRepeat: [ out nextPut: 0 ].
		  self
			  appendUint16LE: eType to: out;
			  appendUint16LE: eMachine to: out;
			  appendUint32LE: 1 to: out;
			  appendUint64LE: 0 to: out;
			  appendUint64LE: 0 to: out;
			  appendUint64LE: shoff to: out;
			  appendUint32LE: 0 to: out;
			  appendUint16LE: 64 to: out;
			  appendUint16LE: 0 to: out;
			  appendUint16LE: 0 to: out;
			  appendUint16LE: 64 to: out;
			  appendUint16LE: hdrShnum to: out;
			  appendUint16LE: hdrShstr to: out.
		  out nextPutAll: bodyStream contents.
		  "Section 0 (SHT_NULL, or extended sh_size=numSecs, sh_link=shstrSecIdx)"
		  self
			  appendSectionHeaderNameOff: 0
			  type: 0
			  flags: 0
			  offset: 0
			  size: (useExt
					   ifTrue: [ numSecs ]
					   ifFalse: [ 0 ])
			  link: (useExt
					   ifTrue: [ shstrSecIdx ]
					   ifFalse: [ 0 ])
			  info: 0
			  entsize: 0
			  to: out.
		  secDefs do: [ :sd |
			  self
				  appendSectionHeaderNameOff: (sd at: #nameOff)
				  type: (sd at: #type)
				  flags: (sd at: #flags)
				  offset: (sd at: #offset)
				  size: (sd at: #size)
				  link: (sd at: #link)
				  info: (sd at: #info)
				  entsize: (sd at: #entsize)
				  to: out ] ]
]

{ #category : 'private - elf64 builder' }
LLVMElf64StencilExtractorTest >> internString: aString into: byteStream offsets: offsetDict [

	^ offsetDict at: aString ifAbsentPut: [
		  | off |
		  off := byteStream position.
		  byteStream
			  nextPutAll: aString utf8Encoded;
			  nextPut: 0.
		  off ]
]

{ #category : 'tests' }
LLVMElf64StencilExtractorTest >> testAArch64CondBranchFallthroughColdInversionAndRedirection [
	"Test AArch64 Case 1 (`b.eq fallthrough; b cold` -> `b.ne cold`, 4B trimmed)
	 and Case 2 (`b.eq -> cold_b; ...; b fallthrough; b cold` -> `b.eq HOLE_COLD`, 8B trimmed)."

	| elf hdr |
	elf := self
		       buildElf64Machine: 183
		       stencils: {
				       (Dictionary new
					        at: #name put: 'stencil_jit_prologue_0';
					        at: #code put: #[
							        16r1F 16r20 16r03 16rD5
							        16r00 16r00 16r00 16r54
							        16r00 16r00 16r00 16r14 ];
					        at: #relocs put: {
							        (Dictionary new
								         at: #offset put: 4;
								         at: #symbol put: '__vm_hole_fallthrough';
								         at: #type put: 280;
								         at: #addend put: 0;
								         yourself).
							        (Dictionary new
								         at: #offset put: 8;
								         at: #symbol put: '__vm_hole_cold';
								         at: #type put: 282;
								         at: #addend put: 0;
								         yourself) };
					        yourself).
				       (Dictionary new
					        at: #name put: 'stencil_jit_prologue_1';
					        at: #code put: #[
							        16r60 16r00 16r00 16r54
							        16r1F 16r20 16r03 16rD5
							        16r00 16r00 16r00 16r14
							        16r00 16r00 16r00 16r14 ];
					        at: #relocs put: {
							        (Dictionary new
								         at: #offset put: 8;
								         at: #symbol put: '__vm_hole_fallthrough';
								         at: #type put: 282;
								         at: #addend put: 0;
								         yourself).
							        (Dictionary new
								         at: #offset put: 12;
								         at: #symbol put: '__vm_hole_cold';
								         at: #type put: 282;
								         at: #addend put: 0;
								         yourself) };
					        yourself).
				       (Dictionary new
					        at: #name put: 'stencil_jit_prologue_cold';
					        at: #code put: #[ 16r00 16r00 16r00 16r14 ];
					        at: #relocs put: { (Dictionary new
							         at: #offset put: 0;
							         at: #symbol put: '__vm_hole_fallthrough';
							         at: #type put: 282;
							         at: #addend put: 0;
							         yourself) };
					        yourself) }.
	hdr := LLVMElf64StencilExtractor extractFromObjectBytes: elf.
	"Case 1: 0x54000000 (b.eq) inverted to 0x54000001 (b.ne) targeting HOLE_COLD, trailing b trimmed (12 -> 8 bytes)"
	self assert: (hdr includesSubstring:
			 'llvmir_aarch64_stencil_jit_prologue_0_code[] = { 0x1f, 0x20, 0x03, 0xd5, 0x01, 0x00, 0x00, 0x54 };').
	self assert: (hdr includesSubstring:
			 'llvmir_aarch64_stencil_jit_prologue_0_relocs[] = { { 4, RELOC_A64_CONDBR19, HOLE_COLD, 0 } };').
	"Case 2: b.eq +12 (0x54000060) cleared to 0x54000000 with RELOC_A64_CONDBR19 -> HOLE_COLD, both trailing b trimmed (16 -> 8 bytes)"
	self assert: (hdr includesSubstring:
			 'llvmir_aarch64_stencil_jit_prologue_1_code[] = { 0x00, 0x00, 0x00, 0x54, 0x1f, 0x20, 0x03, 0xd5 };').
	self assert: (hdr includesSubstring:
			 'llvmir_aarch64_stencil_jit_prologue_1_relocs[] = { { 0, RELOC_A64_CONDBR19, HOLE_COLD, 0 } };').
	"Cold companion never trimmed and wired in descriptor"
	self assert: (hdr includesSubstring:
			 '{ "stencil_jit_prologue_0", llvmir_aarch64_stencil_jit_prologue_0_code, 8, 1, llvmir_aarch64_stencil_jit_prologue_0_relocs, 0x00000000U, ST_AARCH64_STENCIL_JIT_PROLOGUE_COLD },')
]

{ #category : 'tests' }
LLVMElf64StencilExtractorTest >> testAArch64TrailingJump26TrimmingVsCondBranchPreservation [
	"Verify 4-byte 0x14000000 R_AARCH64_JUMP26 trailing HOLE_FALLTHROUGH is trimmed on hot stencils,
	 whereas a trailing conditional branch (0x54000000 R_AARCH64_CONDBR19) or cold companion is NOT trimmed."

	| elf hdr |
	elf := self
		       buildElf64Machine: 183
		       stencils: {
				       (Dictionary new
					        at: #name put: 'stencil_push_nil_s0';
					        at: #code
					        put: #[ 16r1F 16r20 16r03 16rD5 16r00 16r00 16r00 16r14 ];
					        at: #relocs put: { (Dictionary new
							         at: #offset put: 4;
							         at: #symbol put: '__vm_hole_fallthrough';
							         at: #type put: 282;
							         at: #addend put: 0;
							         yourself) };
					        yourself).
				       (Dictionary new
					        at: #name put: 'stencil_ext_nop_s0';
					        at: #code put: #[ 16r00 16r00 16r00 16r14 ];
					        at: #relocs put: { (Dictionary new
							         at: #offset put: 0;
							         at: #symbol put: '__vm_hole_fallthrough';
							         at: #type put: 282;
							         at: #addend put: 0;
							         yourself) };
					        yourself).
				       (Dictionary new
					        at: #name put: 'stencil_jump_true_s0';
					        at: #code
					        put: #[ 16r1F 16r20 16r03 16rD5 16r00 16r00 16r00 16r54 ];
					        at: #relocs put: { (Dictionary new
							         at: #offset put: 4;
							         at: #symbol put: '__vm_hole_fallthrough';
							         at: #type put: 280;
							         at: #addend put: 0;
							         yourself) };
					        yourself).
				       (Dictionary new
					        at: #name put: 'stencil_send_add_s1';
					        at: #code
					        put: #[ 16r1F 16r20 16r03 16rD5 16r00 16r00 16r00 16r14 ];
					        at: #relocs put: { (Dictionary new
							         at: #offset put: 4;
							         at: #symbol put: '__vm_hole_fallthrough';
							         at: #type put: 282;
							         at: #addend put: 0;
							         yourself) };
					        yourself) }.
	hdr := LLVMElf64StencilExtractor extractFromObjectBytes: elf.
	self assert:
		(hdr includesSubstring: '#ifndef PHARO_LLVMIR_STENCILS_AARCH64_H').
	"Hot stencil trailing 0x14000000 R_AARCH64_JUMP26 trimmed from 8 -> 4 bytes, 0 relocs"
	self assert: (hdr includesSubstring:
			 'llvmir_aarch64_stencil_push_nil_s0_code[] = { 0x1f, 0x20, 0x03, 0xd5 };').
	self assert: (hdr includesSubstring:
			 '{ "stencil_push_nil_s0", llvmir_aarch64_stencil_push_nil_s0_code, 4, 0, NULL, 0x00000000U, 0xFFFFU },').
	"Empty AArch64 stencil emits 4-byte NOP literal in C array while reporting size 0"
	self assert: (hdr includesSubstring:
			 'llvmir_aarch64_stencil_ext_nop_s0_code[] = { 0x1f, 0x20, 0x03, 0xd5 };').
	self assert: (hdr includesSubstring:
			 '{ "stencil_ext_nop_s0", llvmir_aarch64_stencil_ext_nop_s0_code, 0, 0, NULL, 0x00000000U, 0xFFFFU },').
	"Conditional branch R_AARCH64_CONDBR19 is NOT trimmed"
	self assert: (hdr includesSubstring:
			 '{ "stencil_jump_true_s0", llvmir_aarch64_stencil_jump_true_s0_code, 8, 1, llvmir_aarch64_stencil_jump_true_s0_relocs, 0x00000000U, 0xFFFFU },').
	"Exact cold companion stencil_send_add_s1 is NEVER trimmed"
	self assert: (hdr includesSubstring:
			 '{ "stencil_send_add_s1", llvmir_aarch64_stencil_send_add_s1_code, 8, 1, llvmir_aarch64_stencil_send_add_s1_relocs, 0x00000000U, 0xFFFFU },')
]

{ #category : 'tests' }
LLVMElf64StencilExtractorTest >> testAnnotateMachineCodeX8664JccMaskAndRsbSafety [
	"Verify pure-Smalltalk machine-code annotation computes Intel 32-byte JCC-erratum masks
	 and rejects mid-stencil %rsp red-zone spills / Darwin x18 accesses."

	| validX64 hdr badX64 badA64 |
	"5-byte jmp rel32 at offset 0: crosses/ends on 32-byte boundary for alignments 27..31 -> 0xf8000000U"
	validX64 := self
		            buildElf64Machine: 62
		            stencils: { (Dictionary new
				             at: #name put: 'stencil_jump_fwd_s0';
				             at: #code put: #[ 16rE9 16r00 16r00 16r00 16r00 ];
				             at: #relocs put: { (Dictionary new
						              at: #offset put: 1;
						              at: #symbol put: '__vm_hole_target';
						              at: #type put: 4;
						              at: #addend put: -4;
						              yourself) };
				             yourself) }.
	hdr := LLVMElf64StencilExtractor
		       extractFromObjectBytes: validX64
		       annotateMachineCode: true.
	self assert: (hdr includesSubstring:
			 '{ "stencil_jump_fwd_s0", llvmir_x86_64_stencil_jump_fwd_s0_code, 5, 1, llvmir_x86_64_stencil_jump_fwd_s0_relocs, 0xf8000000U, 0xFFFFU },').

	"Mid-stencil `movq %r10, -0x10(%rsp)` (4c 89 54 24 f0) after `nop` (90)"
	badX64 := self
		          buildElf64Machine: 62
		          stencils: { (Dictionary new
				           at: #name put: 'stencil_bad_rsp_spill';
				           at: #code
				           put: #[ 16r90 16r4C 16r89 16r54 16r24 16rF0 ];
				           yourself) }.
	self
		assertErrorSubstring:
		'RSB safety violation in x86-64 stencil ''stencil_bad_rsp_spill'' at byte +1'
		in: [
			LLVMElf64StencilExtractor
				extractFromObjectBytes: badX64
				annotateMachineCode: true ].

	"AArch64 `movz x18, #0` (0xD2800012 -> 12 00 80 D2) violates Darwin x18 platform reserve"
	badA64 := self
		          buildElf64Machine: 183
		          stencils: { (Dictionary new
				           at: #name put: 'stencil_bad_x18';
				           at: #code put: #[ 16r12 16r00 16r80 16rD2 ];
				           yourself) }.
	self
		assertErrorSubstring:
		'Darwin x18 safety violation in AArch64 stencil ''stencil_bad_x18'''
		in: [
			LLVMElf64StencilExtractor
				extractFromObjectBytes: badA64
				annotateMachineCode: true ]
]

{ #category : 'tests' }
LLVMElf64StencilExtractorTest >> testAArch64FpSimdSystemRegAndFailClosedMachineCodeChecks [
	"Verify M2 AArch64 machine-code validator catches FP/SIMD <-> GPR transfers to x18/x30,
	 mrs/msr system-register transfers to x18/x30, direct bl, unguarded x30, mismatched
	 shrink-wrap str x30 without ldr x30, unguarded ret, and unknown instruction encodings."

	| badShrinkWrapElf |
	"1. FP/SIMD <-> GPR transfers touching Darwin-reserved x18:
	    fmov x18, d0 (0x9E660012), fmov d0, x18 (0x9E670240), fcvtzs x18, d0 (0x9E780012),
	    umov x18, v0.d[0] (0x4E083C12), dup v0.2d, x18 (0x4E080E40)"
	#( 16r9E660012 16r9E670240 16r9E780012 16r4E083C12 16r4E080E40 ) do: [ :badWord |
		self
			assertErrorSubstring: 'Darwin x18 safety violation'
			in: [
				LLVMElf64StencilExtractor
					extractFromObjectBytes:
						(self buildA64ElfNamed: 'stencil_bad_fp_x18' words: { badWord })
					annotateMachineCode: true ] ].

	"2. FP <-> GPR transfers touching x30 (LR) in a non-PIC stencil:
	    fmov x30, d0 (0x9E66001E) and fmov d0, x30 (0x9E6703C0)"
	#( 16r9E66001E 16r9E6703C0 ) do: [ :badX30Word |
		self
			assertErrorSubstring: 'touches x30'
			in: [
				LLVMElf64StencilExtractor
					extractFromObjectBytes:
						(self buildA64ElfNamed: 'stencil_bad_fp_x30' words: { badX30Word })
					annotateMachineCode: true ] ].

	"3. System register transfers mrs x18, nzcv (0xD53B4212) / msr nzcv, x18 (0xD51B4212) / mrs x30, nzcv (0xD53B421E)"
	#( 16rD53B4212 16rD51B4212 ) do: [ :sysX18 |
		self
			assertErrorSubstring: 'Darwin x18 safety violation'
			in: [
				LLVMElf64StencilExtractor
					extractFromObjectBytes:
						(self buildA64ElfNamed: 'stencil_bad_mrs_x18' words: { sysX18 })
					annotateMachineCode: true ] ].
	self
		assertErrorSubstring: 'touches x30'
		in: [
			LLVMElf64StencilExtractor
				extractFromObjectBytes:
					(self buildA64ElfNamed: 'stencil_bad_mrs_x30' words: #( 16rD53B421E ))
				annotateMachineCode: true ].

	"4. Direct bl, unguarded x30, mismatched shrink-wrap str x30 without ldr x30, and unguarded ret"
	self
		assertErrorSubstring: 'executes bl/blr'
		in: [
			LLVMElf64StencilExtractor
				extractFromObjectBytes:
					(self buildA64ElfNamed: 'stencil_bad_nonpic_bl' words: #( 16r94000000 ))
				annotateMachineCode: true ].
	self
		assertErrorSubstring: 'uses bl'
		in: [
			LLVMElf64StencilExtractor
				extractFromObjectBytes:
					(self buildA64ElfNamed: 'stencil_send_pic_0_s0' words: #( 16r94000000 ))
				annotateMachineCode: true ].
	self
		assertErrorSubstring: 'touches x30'
		in: [
			LLVMElf64StencilExtractor
				extractFromObjectBytes:
					(self buildA64ElfNamed: 'stencil_bad_unguarded_x30' words: #( 16rD280001E ))
				annotateMachineCode: true ].
	badShrinkWrapElf := self
		                    buildElf64Machine: 183
		                    stencils: { (Dictionary new
				                     at: #name put: 'stencil_send_pic_0_s0';
				                     at: #code put: #[
						                     16r01 16r00 16r00 16r54
						                     16rFE 16r0F 16r1F 16rF8
						                     16r00 16r02 16r3F 16rD6 ];
				                     at: #relocs put: { (Dictionary new
						                      at: #offset put: 0;
						                      at: #symbol put: '__vm_hole_cold';
						                      at: #type put: 280;
						                      at: #addend put: 0;
						                      yourself) };
				                     yourself) }.
	self
		assertErrorSubstring: 'expected exactly 1 str_x30 / blr / ldr_x30'
		in: [
			LLVMElf64StencilExtractor
				extractFromObjectBytes: badShrinkWrapElf
				annotateMachineCode: true ].
	self
		assertErrorSubstring: 'executes ret'
		in: [
			LLVMElf64StencilExtractor
				extractFromObjectBytes:
					(self buildA64ElfNamed: 'stencil_bad_nonret_ret' words: #( 16rD65F03C0 ))
				annotateMachineCode: true ].

	"5. Fail-closed on unrecognized AArch64 instruction encoding (UDF #0 = 0x00000000)"
	self
		assertErrorSubstring: 'Unhandled AArch64 instruction word 0x00000000'
		in: [
			LLVMElf64StencilExtractor
				extractFromObjectBytes:
					(self buildA64ElfNamed: 'stencil_bad_udf' words: #( 16r00000000 ))
				annotateMachineCode: true ]
]

{ #category : 'tests' }
LLVMElf64StencilExtractorTest >> testAArch64LoadLiteralDoesNotTriggerFalsePositiveX18OrSp [
	"Verify m1: PC-relative load-literal `ldr x0, #72` (imm19=18, 0x58000240) and
	 `ldr x0, #124` (imm19=31, 0x580003E0) do NOT misinterpret imm19 bits [9:5] as Rn=x18/sp,
	 and FP destination registers d18/d30 in `fmov d18, x0` (0x9E670012) / `fmov d30, x0` (0x9E67001E)
	 are not confused with GPRs x18/x30, while `ldr x18, #0` (0x58000012) is still rejected."

	| okElf hdr |
	okElf := self
		         buildA64ElfNamed: 'stencil_ok_ldr_literal'
		         words: #( 16r58000240 16r580003E0 16r9E670012 16r9E67001E ).
	hdr := LLVMElf64StencilExtractor
		       extractFromObjectBytes: okElf
		       annotateMachineCode: true.
	self assert: (hdr includesSubstring: 'llvmir_aarch64_stencil_ok_ldr_literal_code').

	self
		assertErrorSubstring: 'Darwin x18 safety violation'
		in: [
			LLVMElf64StencilExtractor
				extractFromObjectBytes:
					(self buildA64ElfNamed: 'stencil_bad_ldr_lit_x18' words: #( 16r58000012 ))
				annotateMachineCode: true ]
]

{ #category : 'tests' }
LLVMElf64StencilExtractorTest >> testColdCompanionMappingAcrossAllStencilFamilies [
	"Verify isColdCompanionStencil: and resolveColdCompanionName: across every stencil family."

	"Cold companions themselves return true for isColdCompanionStencil: and nil for resolveColdCompanionName:"
	#(
		'stencil_jit_prologue_cold'
		'stencil_send_pic_0_cold'
		'stencil_send_eq_cold_s0'
		'stencil_send_eq_cold_s1'
		'stencil_send_add_s1'
		'stencil_send_sub_s1'
		'stencil_send_at_s1'
		'stencil_send_at_put_s1'
		'stencil_jit_return_slow_na0'
		'stencil_jit_return_slow_s1_nan'
		'stencil_jit_return_block_slow_na1'
		'stencil_jit_cold_fallback_s0'
		'stencil_jit_cold_fallback_s1'
	) do: [ :coldName |
		self assert:
			(LLVMElf64StencilExtractor isColdCompanionStencil: coldName).
		self assert:
			(LLVMElf64StencilExtractor resolveColdCompanionName: coldName)
				isNil ].

	"1. Prologue family"
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_jit_prologue_3')
		equals: 'stencil_jit_prologue_cold'.

	"2. Monomorphic/polymorphic PIC & special PIC sends (including _smi_s1)"
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_send_pic_0_s0')
		equals: 'stencil_send_pic_0_cold'.
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_send_pic_0_smi_s1')
		equals: 'stencil_send_pic_0_cold'.
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_send_pic_n_s1')
		equals: 'stencil_send_pic_n_cold'.
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_send_pic_special_2_s0')
		equals: 'stencil_send_pic_special_2_cold'.

	"3. Super PIC sends"
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_send_super_pic_1_s1')
		equals: 'stencil_send_super_pic_1_cold'.
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_send_super_pic_n_s0')
		equals: 'stencil_send_super_pic_n_cold'.

	"4. Store ivar & push lit var -> cold fallback s0/s1"
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_pop_store_ivar_7_s0')
		equals: 'stencil_jit_cold_fallback_s0'.
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_pop_store_ivar_u8_s1')
		equals: 'stencil_jit_cold_fallback_s1'.
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_store_ivar_u8_s0')
		equals: 'stencil_jit_cold_fallback_s0'.
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_push_lit_var_0_s1')
		equals: 'stencil_jit_cold_fallback_s1'.
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_push_lit_var_u8_s0')
		equals: 'stencil_jit_cold_fallback_s0'.

	"5. Fused push + 0-arg PIC send"
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_fused_push_ivar_send_pic_0_s1')
		equals: 'stencil_send_pic_0_cold'.

	"6. Fused push + ret top"
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_fused_push_ivar_ret_top_na2_s0')
		equals: 'stencil_jit_return_slow_na2'.
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_fused_push_temp_ret_top_nan_s0')
		equals: 'stencil_jit_return_slow_nan'.

	"7. Fast/cold split sends and fused bytecodes"
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_send_eq_fast_s0')
		equals: 'stencil_send_eq_cold_s0'.
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_fused_eq_jfalse_fast_s1')
		equals: 'stencil_fused_eq_jfalse_cold_s1'.

	"8. Method & block returns (TOS-sensitive s1 top vs s0/constant)"
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_return_rcvr_na0_s1')
		equals: 'stencil_jit_return_slow_na0'.
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_return_top_na1_s0')
		equals: 'stencil_jit_return_slow_na1'.
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_return_top_na1_s1')
		equals: 'stencil_jit_return_slow_s1_na1'.
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_return_nil_block_na2_s1')
		equals: 'stencil_jit_return_block_slow_na2'.
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_return_top_block_nan_s1')
		equals: 'stencil_jit_return_block_slow_s1_nan'.

	"9. Inline-cold fused arithmetic & comparisons"
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_fused_add_temp_s1')
		equals: 'stencil_fused_add_temp_cold_s1'.
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_fused_add_temps_store_s0')
		equals: 'stencil_fused_add_temps_store_cold_s0'.

	#( 'lt' 'le' ) do: [ :op |
		#( 's0' 's1' ) do: [ :state |
			self
				assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
						 'stencil_fused_' , op , '_imm_jfalse_' , state)
				equals: 'stencil_fused_' , op , '_imm_jfalse_cold_' , state ] ].
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName: 'stencil_send_lt_fast_s1')
		equals: 'stencil_send_lt_cold_s1'.

	"10. Generic cold-fallback fused bytecodes"
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_fused_add_one_s0')
		equals: 'stencil_jit_cold_fallback_s0'.
	self
		assert: (LLVMElf64StencilExtractor resolveColdCompanionName:
				 'stencil_fused_dup_is_nil_jtrue_s1')
		equals: 'stencil_jit_cold_fallback_s1'.

	"11. Pure hot straight-line stencils without cold path return nil"
	self assert:
		(LLVMElf64StencilExtractor resolveColdCompanionName:
			 'stencil_push_rcvr_s0') isNil
]

{ #category : 'tests' }
LLVMElf64StencilExtractorTest >> testExtendedShnumAndShstrndxDecoding [
	"Verify ELF64 extended section header numbering (e_shnum == 0 -> sec0.sh_size,
	 e_shstrndx == SHN_XINDEX (0xFFFF) -> sec0.sh_link, and st_shndx == SHN_XINDEX -> SHT_SYMTAB_SHNDX)."

	| elfNormal elfExtended reader |
	elfNormal := self
		             buildElf64Machine: 62
		             stencils: { (Dictionary new
				              at: #name put: 'stencil_push_true_s0';
				              at: #code put: #[ 16r4D 16r8B 16r75 16r08 ];
				              yourself) }.
	elfExtended := self
		               buildElf64Machine: 62
		               stencils: { (Dictionary new
				                at: #name put: 'stencil_push_true_s0';
				                at: #code put: #[ 16r4D 16r8B 16r75 16r08 ];
				                yourself) }
		               eType: 1
		               eiClass: 2
		               eiData: 1
		               magic: #[ 16r7F 16r45 16r4C 16r46 ]
		               useExtendedShnum: true.
	self
		assert: (LLVMElf64ObjectReader uint16LEFrom: elfExtended at: 60)
		equals: 0.
	self
		assert: (LLVMElf64ObjectReader uint16LEFrom: elfExtended at: 62)
		equals: 16rFFFF.
	reader := LLVMElf64ObjectReader on: elfExtended.
	self assert: ((reader symbols at: 2) at: #rawShndx) equals: 16rFFFF.
	self assert: ((reader symbols at: 2) at: #shndx) equals: 1.
	self
		assert: (LLVMElf64StencilExtractor extractFromObjectBytes: elfExtended)
		equals: (LLVMElf64StencilExtractor extractFromObjectBytes: elfNormal)
]

{ #category : 'tests' }
LLVMElf64StencilExtractorTest >> testFileExtractionWritesUtf8LfOnlyWhenChanged [
	"Verify extractFromObjectFile: and extractFromObjectFile:toHeaderFile:
	 emit pure LF line endings and preserve file contents/timestamp on unchanged re-runs."

	| tmpDir objFile hdrFile elf text1 diskBytes |
	tmpDir := FileLocator temp
	          / ('llvm_elf64_stencil_test_' , UUID new asString36).
	tmpDir ensureCreateDirectory.
	[
		objFile := tmpDir / 'synthetic_stencils.o'.
		hdrFile := tmpDir / 'synthetic_stencils.h'.
		elf := self
			       buildElf64Machine: 62
			       stencils: { (Dictionary new
					        at: #name put: 'stencil_dup_s0';
					        at: #code put: #[ 16r4D 16r8B 16r34 16r24 ];
					        yourself) }.
		objFile binaryWriteStreamDo: [ :s | s nextPutAll: elf ].

		text1 := LLVMElf64StencilExtractor extractFromObjectFile:
			         objFile pathString.
		self deny: (text1 includes: Character cr).
		self assert: text1 last equals: Character lf.

		LLVMElf64StencilExtractor
			extractFromObjectFile: objFile pathString
			toHeaderFile: hdrFile pathString.
		self assert: hdrFile exists.
		diskBytes := hdrFile binaryReadStreamDo: [ :s | s contents ].
		self assert: diskBytes equals: text1 utf8Encoded.

		"Second run with identical input succeeds idempotently"
		LLVMElf64StencilExtractor
			extractFromObjectFile: objFile pathString
			toHeaderFile: hdrFile pathString.
		self
			assert: (hdrFile binaryReadStreamDo: [ :s | s contents ])
			equals: diskBytes ]
		ensure: [ tmpDir ensureDeleteAll ]
]

{ #category : 'tests' }
LLVMElf64StencilExtractorTest >> testMissingColdCompanionInObjectSignalsError [

	| elf |
	elf := self
		       buildElf64Machine: 62
		       stencils: { (Dictionary new
				        at: #name put: 'stencil_send_pic_0_s0';
				        at: #code put: #[ 16r90 ];
				        yourself) }.
	self
		assertErrorSubstring:
		'Cold companion ''stencil_send_pic_0_cold'' for stencil ''stencil_send_pic_0_s0'' not found'
		in: [ LLVMElf64StencilExtractor extractFromObjectBytes: elf ]
]

{ #category : 'tests' }
LLVMElf64StencilExtractorTest >> testRejectsGotRelocationsOnX8664AndAArch64 [
	"Verify R_X86_64_GOTPCREL (9) and R_AARCH64_ADR_GOT_PAGE (311) raise explicit Errors."

	| x64GotElf a64GotElf |
	x64GotElf := self
		             buildElf64Machine: 62
		             stencils: { (Dictionary new
				              at: #name put: 'stencil_bad_got_x64';
				              at: #code
				              put: #[ 16r48 16r8B 16r05 16r00 16r00 16r00 16r00 ];
				              at: #relocs put: { (Dictionary new
						               at: #offset put: 3;
						               at: #symbol put: '__vm_hole_pic0';
						               at: #type put: 9;
						               at: #addend put: -4;
						               yourself) };
				              yourself) }.
	self
		should: [
			[ LLVMElf64StencilExtractor extractFromObjectBytes: x64GotElf ]
				on: Error
				do: [ :ex |
					self assert: (ex messageText includesSubstring: 'GOT').
					ex pass ] ]
		raise: Error.

	a64GotElf := self
		             buildElf64Machine: 183
		             stencils: { (Dictionary new
				              at: #name put: 'stencil_bad_got_a64';
				              at: #code put: #[ 16r00 16r00 16r00 16r90 ];
				              at: #relocs put: { (Dictionary new
						               at: #offset put: 0;
						               at: #symbol put: '__vm_hole_pic0';
						               at: #type put: 311;
						               at: #addend put: 0;
						               yourself) };
				              yourself) }.
	self
		should: [
			[ LLVMElf64StencilExtractor extractFromObjectBytes: a64GotElf ]
				on: Error
				do: [ :ex |
					self assert: (ex messageText includesSubstring: 'GOT').
					ex pass ] ]
		raise: Error
]

{ #category : 'tests' }
LLVMElf64StencilExtractorTest >> testRejectsInvalidElfHeadersAndEntryRspMutation [
	"Verify non-ELF magic, 32-bit EI_CLASS, big-endian EI_DATA, non-ET_REL, unsupported e_machine,
	 and x86-64 entry push/sub %rsp RSB violations all signal explicit Errors."

	| spec badMagic badClass badEndian badType badMachine badPushRsp badSubRsp |
	spec := { (Dictionary new
		         at: #name put: 'stencil_nop';
		         at: #code put: #[ 16r90 ];
		         yourself) }.
	badMagic := self
		            buildElf64Machine: 62
		            stencils: spec
		            eType: 1
		            eiClass: 2
		            eiData: 1
		            magic: #[ 16rCA 16rFE 16rBA 16rBE ]
		            useExtendedShnum: false.
	badClass := self
		            buildElf64Machine: 62
		            stencils: spec
		            eType: 1
		            eiClass: 1
		            eiData: 1
		            magic: #[ 16r7F 16r45 16r4C 16r46 ]
		            useExtendedShnum: false.
	badEndian := self
		             buildElf64Machine: 62
		             stencils: spec
		             eType: 1
		             eiClass: 2
		             eiData: 2
		             magic: #[ 16r7F 16r45 16r4C 16r46 ]
		             useExtendedShnum: false.
	badType := self
		           buildElf64Machine: 62
		           stencils: spec
		           eType: 2
		           eiClass: 2
		           eiData: 1
		           magic: #[ 16r7F 16r45 16r4C 16r46 ]
		           useExtendedShnum: false.
	badMachine := self
		              buildElf64Machine: 243
		              stencils: spec
		              eType: 1
		              eiClass: 2
		              eiData: 1
		              magic: #[ 16r7F 16r45 16r4C 16r46 ]
		              useExtendedShnum: false.
	badPushRsp := self
		              buildElf64Machine: 62
		              stencils: { (Dictionary new
				               at: #name put: 'stencil_bad_push';
				               at: #code put: #[ 16r55 16r90 ];
				               yourself) }.
	badSubRsp := self
		             buildElf64Machine: 62
		             stencils: { (Dictionary new
				              at: #name put: 'stencil_bad_sub_rsp';
				              at: #code put: #[ 16r48 16r83 16rEC 16r10 ];
				              yourself) }.

	{
		{ #[ 16r7F 16r45 ]. 'truncated header' }.
		{ badMagic. 'Invalid ELF64 magic' }.
		{ badClass. 'EI_CLASS=2' }.
		{ badEndian. 'EI_DATA=1' }.
		{ badType. 'ET_REL=1' }.
		{ badMachine. 'Unsupported ELF64 e_machine=243' }.
		{ badPushRsp. 'modifies %rsp at entry' }.
		{ badSubRsp. 'modifies %rsp at entry' } } do: [ :pair |
		self
			assertErrorSubstring: pair second
			in: [ LLVMElf64StencilExtractor extractFromObjectBytes: pair first ] ].
	self
		assertErrorSubstring: 'does not match expected --arch aarch64'
		in: [
			LLVMElf64StencilExtractor
				extractFromObjectBytes: (self
						 buildElf64Machine: 62
						 stencils: { (Dictionary new
								  at: #name put: 'stencil_ok_nop';
								  at: #code put: #[ 16r90 ];
								  yourself) })
				expectedArch: 'aarch64'
				annotateMachineCode: false ]
]

{ #category : 'tests' }
LLVMElf64StencilExtractorTest >> testRejectsUnknownHoleSymbolAndUnsupportedRelocType [

	| unknownHoleElf unknownRelocElf |
	unknownHoleElf := self
		                  buildElf64Machine: 62
		                  stencils: { (Dictionary new
				                   at: #name put: 'stencil_bad_sym';
				                   at: #code
				                   put: #[ 16rE9 16r00 16r00 16r00 16r00 ];
				                   at: #relocs put: { (Dictionary new
						                    at: #offset put: 1;
						                    at: #symbol put: '__vm_hole_nonexistent';
						                    at: #type put: 4;
						                    at: #addend put: -4;
						                    yourself) };
				                   yourself) }.
	self
		assertErrorSubstring: 'Unexpected relocation symbol ''__vm_hole_nonexistent'''
		in: [ LLVMElf64StencilExtractor extractFromObjectBytes: unknownHoleElf ].

	unknownRelocElf := self
		                   buildElf64Machine: 62
		                   stencils: { (Dictionary new
				                    at: #name put: 'stencil_bad_reloc';
				                    at: #code
				                    put: #[ 16rE9 16r00 16r00 16r00 16r00 ];
				                    at: #relocs put: { (Dictionary new
						                     at: #offset put: 1;
						                     at: #symbol put: '__vm_hole_target';
						                     at: #type put: 999;
						                     at: #addend put: 0;
						                     yourself) };
				                    yourself) }.
	self
		assertErrorSubstring: 'Unsupported relocation type 999'
		in: [ LLVMElf64StencilExtractor extractFromObjectBytes: unknownRelocElf ]
]

{ #category : 'tests' }
LLVMElf64StencilExtractorTest >> testRelocationExtractionAndNegativeSignedAddendDecoding [
	"Verify signed 64-bit two's-complement r_addend decoding (-4, +16, 0) and __vm_imm_* alias mapping."

	| elf hdr |
	elf := self
		       buildElf64Machine: 62
		       stencils: { (Dictionary new
				        at: #name put: 'stencil_sample_relocs_s0';
				        at: #code put: #[
						        16r48 16r8B 16r83 16r00 16r00 16r00 16r00
						        16r48 16r8D 16r05 16r00 16r00 16r00 16r00
						        16rE9 16r00 16r00 16r00 16r00 ];
				        at: #relocs put: {
						        (Dictionary new
							         at: #offset put: 3;
							         at: #symbol put: '__vm_imm_imm0';
							         at: #type put: 11;
							         at: #addend put: 16;
							         yourself).
						        (Dictionary new
							         at: #offset put: 10;
							         at: #symbol put: '__vm_hole_pic0';
							         at: #type put: 2;
							         at: #addend put: -4;
							         yourself).
						        (Dictionary new
							         at: #offset put: 15;
							         at: #symbol put: '__vm_hole_target';
							         at: #type put: 4;
							         at: #addend put: -4;
							         yourself) };
				        yourself) }.
	hdr := LLVMElf64StencilExtractor extractFromObjectBytes: elf.
	self assert: (hdr includesSubstring:
			 'llvmir_x86_64_stencil_sample_relocs_s0_relocs[] = { { 3, RELOC_X64_IMM32S, HOLE_IMM0, 16 }, { 10, RELOC_X64_PC32, HOLE_PIC0, -4 }, { 15, RELOC_X64_REL32, HOLE_TARGET, -4 } };')
]

{ #category : 'tests' }
LLVMElf64StencilExtractorTest >> testX64PrefixesAreToldApart [
	"The SIMD check and the decoder read the prefixes by position."

	| extractor |
	extractor := LLVMElf64StencilExtractor new.
	self assert: (extractor scanX64PrefixesIn: #[ 16r58 ] at: 0) equals: { 0. false. false. false. 0 }.
	self assert: (extractor scanX64PrefixesIn: #[ 16r66 16r58 ] at: 0) equals: { 1. true. false. false. 0 }.
	self assert: (extractor scanX64PrefixesIn: #[ 16rF2 16r58 ] at: 0) equals: { 1. false. true. false. 0 }.
	self assert: (extractor scanX64PrefixesIn: #[ 16r90 16rF3 16r48 16r58 ] at: 1) equals: { 3. false. false. true. 16r48 }
]

{ #category : 'tests' }
LLVMElf64StencilExtractorTest >> testX64RexPrefixCountsOnlyNextToTheOpcode [
	"A REX prefix before a legacy prefix has no effect. The stencil decoder and the scan of the SIMD object must agree."

	| extractor |
	extractor := LLVMElf64StencilExtractor new.
	{
		(#[ 16r48 16rB8 1 2 3 4 5 6 7 8 ] -> 10).
		(#[ 16r66 16r48 16rB8 1 2 3 4 5 6 7 8 ] -> 11).
		(#[ 16r48 16r66 16rB8 1 2 16r90 16r90 16r90 16r90 16r90 16r90 ] -> 5).
		(#[ 16r48 16rF3 16rB8 1 2 3 4 16r90 16r90 16r90 16r90 ] -> 7) } do: [ :each |
		self assert: (extractor decodeX64InsnIn: each key at: 0) first equals: each value.
		self
			assert: (LLVMIRVerifierPass3AndSimd
					 scanOneX64SimdInsnIn: each key
					 at: 0
					 extractor: extractor
					 found: Set new
					 forbidden: Set new)
			equals: each value ]
]

{ #category : 'tests' }
LLVMElf64StencilExtractorTest >> testX8664JccFallthroughColdInversionAndInternalBranchGuard [
	"Verify `0F 84 <fallthrough>; E9 <cold>` inverts to `0F 85 <cold>` (trimming 5B),
	 UNLESS an earlier internal branch targets the trailing `E9 <cold>`."

	| elf hdr |
	elf := self
		       buildElf64Machine: 62
		       stencils: {
				       (Dictionary new
					        at: #name put: 'stencil_jit_prologue_invert';
					        at: #code put: #[
							        16r90
							        16r0F 16r84 16r00 16r00 16r00 16r00
							        16rE9 16r00 16r00 16r00 16r00 ];
					        at: #relocs put: {
							        (Dictionary new
								         at: #offset put: 3;
								         at: #symbol put: '__vm_hole_fallthrough';
								         at: #type put: 4;
								         at: #addend put: -4;
								         yourself).
							        (Dictionary new
								         at: #offset put: 8;
								         at: #symbol put: '__vm_hole_cold';
								         at: #type put: 4;
								         at: #addend put: -4;
								         yourself) };
					        yourself).
				       (Dictionary new
					        at: #name put: 'stencil_jit_prologue_guarded';
					        at: #code put: #[
							        16r74 16r06
							        16r0F 16r84 16r00 16r00 16r00 16r00
							        16rE9 16r00 16r00 16r00 16r00 ];
					        at: #relocs put: {
							        (Dictionary new
								         at: #offset put: 4;
								         at: #symbol put: '__vm_hole_fallthrough';
								         at: #type put: 4;
								         at: #addend put: -4;
								         yourself).
							        (Dictionary new
								         at: #offset put: 9;
								         at: #symbol put: '__vm_hole_cold';
								         at: #type put: 4;
								         at: #addend put: -4;
								         yourself) };
					        yourself).
				       (Dictionary new
					        at: #name put: 'stencil_jit_prologue_cold';
					        at: #code put: #[ 16rE9 16r00 16r00 16r00 16r00 ];
					        at: #relocs put: { (Dictionary new
							         at: #offset put: 1;
							         at: #symbol put: '__vm_hole_fallthrough';
							         at: #type put: 4;
							         at: #addend put: -4;
							         yourself) };
					        yourself) }.
	hdr := LLVMElf64StencilExtractor extractFromObjectBytes: elf.
	"Inverted: 0x0f 0x84 -> 0x0f 0x85 targeting HOLE_COLD, size 12 -> 7"
	self assert: (hdr includesSubstring:
			 'llvmir_x86_64_stencil_jit_prologue_invert_code[] = { 0x90, 0x0f, 0x85, 0x00, 0x00, 0x00, 0x00 };').
	self assert: (hdr includesSubstring:
			 'llvmir_x86_64_stencil_jit_prologue_invert_relocs[] = { { 3, RELOC_X64_REL32, HOLE_COLD, -4 } };').
	"Guarded by internal `je +6` (targeting jmpOff=8): NOT inverted or trimmed (remains 13 bytes, 2 relocs)"
	self assert: (hdr includesSubstring:
			 '{ "stencil_jit_prologue_guarded", llvmir_x86_64_stencil_jit_prologue_guarded_code, 13, 2, llvmir_x86_64_stencil_jit_prologue_guarded_relocs, 0x00000000U, ST_X86_64_STENCIL_JIT_PROLOGUE_COLD },')
]

{ #category : 'tests' }
LLVMElf64StencilExtractorTest >> testX8664TrailingJmpTrimmingVsColdCompanionPreservation [
	"Verify 5-byte E9 trailing HOLE_FALLTHROUGH jump is trimmed on hot stencils,
	 empty stencils emit `{ 0x90 }` with descriptor size 0, and cold companions are NEVER trimmed."

	| elf hdr |
	elf := self
		       buildElf64Machine: 62
		       stencils: {
				       (Dictionary new
					        at: #name put: 'stencil_push_rcvr_s0';
					        at: #code
					        put: #[ 16r4D 16r8B 16r34 16r24 16rE9 16r00 16r00 16r00 16r00 ];
					        at: #relocs put: { (Dictionary new
							         at: #offset put: 5;
							         at: #symbol put: '__vm_hole_fallthrough';
							         at: #type put: 4;
							         at: #addend put: -4;
							         yourself) };
					        yourself).
				       (Dictionary new
					        at: #name put: 'stencil_ext_nop_s0';
					        at: #code put: #[ 16rE9 16r00 16r00 16r00 16r00 ];
					        at: #relocs put: { (Dictionary new
							         at: #offset put: 1;
							         at: #symbol put: '__vm_hole_fallthrough';
							         at: #type put: 4;
							         at: #addend put: -4;
							         yourself) };
					        yourself).
				       (Dictionary new
					        at: #name put: 'stencil_jit_cold_fallback_s0';
					        at: #code
					        put: #[ 16r90 16rE9 16r00 16r00 16r00 16r00 ];
					        at: #relocs put: { (Dictionary new
							         at: #offset put: 2;
							         at: #symbol put: '__vm_hole_fallthrough';
							         at: #type put: 4;
							         at: #addend put: -4;
							         yourself) };
					        yourself) }.
	hdr := LLVMElf64StencilExtractor extractFromObjectBytes: elf.
	self assert:
		(hdr includesSubstring: '#ifndef PHARO_LLVMIR_STENCILS_X86_64_H').
	"Hot stencil trimmed from 9 -> 4 bytes and 0 relocs"
	self assert: (hdr includesSubstring:
			 'llvmir_x86_64_stencil_push_rcvr_s0_code[] = { 0x4d, 0x8b, 0x34, 0x24 };').
	self deny:
		(hdr includesSubstring: 'llvmir_x86_64_stencil_push_rcvr_s0_relocs').
	self assert: (hdr includesSubstring:
			 '{ "stencil_push_rcvr_s0", llvmir_x86_64_stencil_push_rcvr_s0_code, 4, 0, NULL, 0x00000000U, 0xFFFFU },').
	"Empty stencil emits `{ 0x90 }` placeholder array with descriptor size = 0"
	self assert: (hdr includesSubstring:
			 'llvmir_x86_64_stencil_ext_nop_s0_code[] = { 0x90 };').
	self assert: (hdr includesSubstring:
			 '{ "stencil_ext_nop_s0", llvmir_x86_64_stencil_ext_nop_s0_code, 0, 0, NULL, 0x00000000U, 0xFFFFU },').
	"Cold companion is NEVER trimmed (retains 6 bytes and HOLE_FALLTHROUGH reloc)"
	self assert: (hdr includesSubstring:
			 'llvmir_x86_64_stencil_jit_cold_fallback_s0_code[] = { 0x90, 0xe9, 0x00, 0x00, 0x00, 0x00 };').
	self assert: (hdr includesSubstring:
			 'llvmir_x86_64_stencil_jit_cold_fallback_s0_relocs[] = { { 2, RELOC_X64_REL32, HOLE_FALLTHROUGH, -4 } };').
	self assert: (hdr includesSubstring:
			 '#define ST_STENCIL_PUSH_RCVR_S0 ST_X86_64_STENCIL_PUSH_RCVR_S0')
]

{ #category : 'tests' }
LLVMElf64StencilExtractorTest >> testX8664TwoByteDecoderHardeningAndReadOnlyMovRsp [
	"Verify M2 & m4 x86-64 machine-code decoder hardening:
	 - 0F C0/C1 xadd and 0F B0/B1 cmpxchg writing %rsp/%spl are rejected;
	 - 0F C8..CF bswap consumes 0 ModR/M bytes (so a following %rsp mutation at +3 is caught)
	   and bswap %rsp/%esp is rejected while bswap %rax / %r12 is allowed;
	 - Unrecognized 0F xx and 0F 38/3A xx opcodes fail closed with explicit Errors;
	 - Read-only `mov rax, rsp` via `48 8B C4` (and `48 89 E0`) is allowed while writes to %rsp are rejected."

	| buildX64 okHdr |
	buildX64 := [ :stName :codeBytes |
		self
			buildElf64Machine: 62
			stencils: { (Dictionary new
					 at: #name put: stName;
					 at: #code put: codeBytes;
					 yourself) } ].

	"1. xadd [rax], rsp (48 0F C1 20), xadd rsp, rax (48 0F C1 C4), xadd [rax], spl (40 0F C0 20),
	    cmpxchg rsp, rax (48 0F B1 C4), cmpxchg spl, al (40 0F B0 C4)"
	{
		#[ 16r48 16r0F 16rC1 16r20 ].
		#[ 16r48 16r0F 16rC1 16rC4 ].
		#[ 16r40 16r0F 16rC0 16r20 ].
		#[ 16r48 16r0F 16rB1 16rC4 ].
		#[ 16r40 16r0F 16rB0 16rC4 ] } do: [ :badBytes |
		self
			assertErrorSubstring: 'RSB safety violation in x86-64 stencil'
			in: [
				LLVMElf64StencilExtractor
					extractFromObjectBytes: (buildX64 value: 'stencil_bad_xadd_cmpxchg' value: badBytes)
					annotateMachineCode: true ] ].

	"2. bswap rax (48 0F C8) followed by lea rsp, [rsp+8] (48 8D 64 24 08) must fail at byte +3,
	    proving 0F C8 consumes 0 ModR/M bytes; and bswap rsp (48 0F CC) / bswap esp (0F CC) fail at +0"
	self
		assertErrorSubstring: 'RSB safety violation in x86-64 stencil ''stencil_bad_after_bswap'' at byte +3'
		in: [
			LLVMElf64StencilExtractor
				extractFromObjectBytes: (buildX64
						 value: 'stencil_bad_after_bswap'
						 value: #[ 16r48 16r0F 16rC8 16r48 16r8D 16r64 16r24 16r08 ])
				annotateMachineCode: true ].
	self
		assertErrorSubstring: 'RSB safety violation in x86-64 stencil ''stencil_bad_bswap_rsp'' at byte +0'
		in: [
			LLVMElf64StencilExtractor
				extractFromObjectBytes: (buildX64 value: 'stencil_bad_bswap_rsp' value: #[ 16r48 16r0F 16rCC ])
				annotateMachineCode: true ].
	self
		assertErrorSubstring: 'RSB safety violation in x86-64 stencil ''stencil_bad_bswap_esp'' at byte +0'
		in: [
			LLVMElf64StencilExtractor
				extractFromObjectBytes: (buildX64 value: 'stencil_bad_bswap_esp' value: #[ 16r0F 16rCC ])
				annotateMachineCode: true ].

	"3. Unknown two-byte (0F 06, 0F FF) and three-byte (0F 38 FF, 0F 3A FF) opcodes fail closed"
	#( #[ 16r0F 16r06 ] #[ 16r0F 16rFF ] ) do: [ :unk2 |
		self
			assertErrorSubstring: 'Unhandled x86-64 two-byte opcode 0x0f'
			in: [
				LLVMElf64StencilExtractor
					extractFromObjectBytes: (buildX64 value: 'stencil_unk_0f' value: unk2)
					annotateMachineCode: true ] ].
	self
		assertErrorSubstring: 'Unhandled x86-64 three-byte opcode 0x0f 0x38 0xff'
		in: [
			LLVMElf64StencilExtractor
				extractFromObjectBytes: (buildX64 value: 'stencil_unk_0f38' value: #[ 16r0F 16r38 16rFF 16rC0 ])
				annotateMachineCode: true ].
	self
		assertErrorSubstring: 'Unhandled x86-64 three-byte opcode 0x0f 0x3a 0xff'
		in: [
			LLVMElf64StencilExtractor
				extractFromObjectBytes: (buildX64 value: 'stencil_unk_0f3a' value: #[ 16r0F 16r3A 16rFF 16rC0 16r00 ])
				annotateMachineCode: true ].

	"4. m4: read-only mov rax, rsp (48 8B C4 and 48 89 E0), bswap rax (48 0F C8), bswap r12 (49 0F CC) are allowed,
	    while writes to %rsp (48 8B E0, 48 8B E4, 48 89 C4) and memory [rsp] reads (48 8B 04 24) are rejected"
	okHdr := LLVMElf64StencilExtractor
		         extractFromObjectBytes: (buildX64
				          value: 'stencil_ok_readonly_rsp_and_bswap'
				          value: #[ 16r48 16r8B 16rC4 16r48 16r89 16rE0 16r48 16r0F 16rC8 16r49 16r0F 16rCC ])
		         annotateMachineCode: true.
	self assert: (okHdr includesSubstring: 'llvmir_x86_64_stencil_ok_readonly_rsp_and_bswap_code').

	{
		#[ 16r48 16r8B 16rE0 ].
		#[ 16r48 16r8B 16rE4 ].
		#[ 16r48 16r89 16rC4 ].
		#[ 16r48 16r8B 16r04 16r24 ] } do: [ :badMovRsp |
		self
			assertErrorSubstring: 'RSB safety violation in x86-64 stencil'
			in: [
				LLVMElf64StencilExtractor
					extractFromObjectBytes: (buildX64 value: 'stencil_bad_mov_rsp' value: badMovRsp)
					annotateMachineCode: true ] ]
]

{ #category : 'tests' }
LLVMElf64StencilExtractorTest >> testAArch64ConditionalSelectCsinvCsnegCsetmDecoding [
	"Verify bit-30 op=1 conditional selects (csinv/csneg/csetm/cneg) decode cleanly
	 while still flagging x18 and x30 operands."

	| okElf hdr |
	"csinv x0, x1, x2, eq (0xDA820020); csneg w3, w4, w5, ne (0x5A851483);
	 csetm x6, eq (0xDA9F13E6); cneg x7, x8, gt (0xDA88D507)"
	okElf := self
		         buildA64ElfNamed: 'stencil_ok_csinv_csneg'
		         words: #( 16rDA820020 16r5A851483 16rDA9F13E6 16rDA88D507 ).
	hdr := LLVMElf64StencilExtractor
		       extractFromObjectBytes: okElf
		       annotateMachineCode: true.
	self assert: (hdr includesSubstring: 'llvmir_aarch64_stencil_ok_csinv_csneg_code').

	"csinv x18, x0, x1, eq (0xDA810012) and csneg x0, x18, x1, eq (0xDA810640) -> Darwin x18 violation"
	#( 16rDA810012 16rDA810640 ) do: [ :badX18 |
		self
			assertErrorSubstring: 'Darwin x18 safety violation'
			in: [
				LLVMElf64StencilExtractor
					extractFromObjectBytes:
						(self buildA64ElfNamed: 'stencil_bad_csinv_x18' words: { badX18 })
					annotateMachineCode: true ] ].

	"csinv x30, x0, x1, eq (0xDA81001E) -> RSB x30 violation"
	self
		assertErrorSubstring: 'touches x30'
		in: [
			LLVMElf64StencilExtractor
				extractFromObjectBytes:
					(self buildA64ElfNamed: 'stencil_bad_csinv_x30' words: #( 16rDA81001E ))
				annotateMachineCode: true ]
]

{ #category : 'tests' }
LLVMElf64StencilExtractorTest >> testAArch64InsElementSimdToSimdDoesNotTreatRnAsGpr [
	"Verify AArch64 INS (element) (`mov v0.b[1], v18.b[1]` = 0x6E030E40, bit 29 = 1)
	 transfers SIMD element to SIMD element with zero GPR operands (not mistaking v18/v30 for x18/x30),
	 while INS (general) (`mov v0.b[1], w18` = 0x4E031E40, bit 29 = 0) still rejects x18."

	| regInfo18 regInfo30 okElf hdr |
	regInfo18 := LLVMElf64StencilExtractor a64GprAndSpForWord: 16r6E030E40.
	self assert: regInfo18 first isEmpty.
	self deny: regInfo18 second.
	regInfo30 := LLVMElf64StencilExtractor a64GprAndSpForWord: 16r6E1427C0.
	self assert: regInfo30 first isEmpty.
	self deny: regInfo30 second.

	okElf := self
		         buildA64ElfNamed: 'stencil_ok_ins_elem'
		         words: #( 16r6E030E40 16r6E1427C0 ).
	hdr := LLVMElf64StencilExtractor
		       extractFromObjectBytes: okElf
		       annotateMachineCode: true.
	self assert: (hdr includesSubstring: 'llvmir_aarch64_stencil_ok_ins_elem_code').

	"INS (general) mov v0.b[1], w18 (0x4E031E40) still catches GPR x18"
	self
		assertErrorSubstring: 'Darwin x18 safety violation'
		in: [
			LLVMElf64StencilExtractor
				extractFromObjectBytes:
					(self buildA64ElfNamed: 'stencil_bad_ins_gpr_x18' words: #( 16r4E031E40 ))
				annotateMachineCode: true ]
]

{ #category : 'tests' }
LLVMElf64StencilExtractorTest >> testX8664BtBtsBtrBtcImmediateOpcodeExtensionDecoding [
	"Verify x86-64 0F BA (bt/bts/btr/btc r/m, imm8) treats ModR/M reg (/4..7) as an opcode extension
	 rather than a GPR operand, allows read-only `bt /4` on %rax and %rsp, and rejects `/5..7` modifying %rsp."

	| buildX64 okHdr |
	buildX64 := [ :stName :codeBytes |
		self
			buildElf64Machine: 62
			stencils: { (Dictionary new
					 at: #name put: stName;
					 at: #code put: codeBytes;
					 yourself) } ].

	"bt $1, %rax (48 0F BA E0 01, reg=/4); bt $7, %rsp (48 0F BA E4 07, read-only /4);
	 bts $1, %rax (48 0F BA E8 01); btr $1, %rcx (48 0F BA F1 01); btc $1, %rdx (48 0F BA FA 01)"
	okHdr := LLVMElf64StencilExtractor
		         extractFromObjectBytes: (buildX64
				          value: 'stencil_ok_bt_imm'
				          value: #[
						          16r48 16r0F 16rBA 16rE0 16r01
						          16r48 16r0F 16rBA 16rE4 16r07
						          16r48 16r0F 16rBA 16rE8 16r01
						          16r48 16r0F 16rBA 16rF1 16r01
						          16r48 16r0F 16rBA 16rFA 16r01 ])
		         annotateMachineCode: true.
	self assert: (okHdr includesSubstring: 'llvmir_x86_64_stencil_ok_bt_imm_code').

	"bts/btr/btc (/5..7) modifying %rsp or memory [%rsp] btl must be rejected"
	{
		#[ 16r48 16r0F 16rBA 16rEC 16r01 ].
		#[ 16r48 16r0F 16rBA 16rF4 16r01 ].
		#[ 16r48 16r0F 16rBA 16rFC 16r01 ].
		#[ 16r0F 16rBA 16r24 16r24 16r01 ] } do: [ :badBt |
		self
			assertErrorSubstring: 'RSB safety violation in x86-64 stencil'
			in: [
				LLVMElf64StencilExtractor
					extractFromObjectBytes: (buildX64 value: 'stencil_bad_bt_rsp' value: badBt)
					annotateMachineCode: true ] ]
]

{ #category : 'tests' }
LLVMElf64StencilExtractorTest >> testX8664SseXmmRegisterFourNotConfusedWithRsp [
	"Verify x86-64 SSE/SIMD 0F / 0F 38 / 0F 3A opcodes with XMM register operands
	 (e.g. 66 0F 3A 21 insertps and F3 0F 7E movq) do NOT treat XMM4 (reg=4 or mod=3 rm=4) as %rsp,
	 while memory [%rsp] operands (mod != 3) and GPR-writing 66 0F 7E movd/movq are still rejected."

	| buildX64 okHdr |
	buildX64 := [ :stName :codeBytes |
		self
			buildElf64Machine: 62
			stencils: { (Dictionary new
					 at: #name put: stName;
					 at: #code put: codeBytes;
					 yourself) } ].

	"insertps $0, %xmm4, %xmm0 (66 0F 3A 21 C4 00); insertps $0, %xmm0, %xmm4 (66 0F 3A 21 E0 00);
	 movq %xmm4, %xmm0 (F3 0F 7E C4); movq %xmm0, %xmm4 (F3 0F 7E E0); pshufb %xmm4, %xmm4 (66 0F 38 00 E4)"
	okHdr := LLVMElf64StencilExtractor
		         extractFromObjectBytes: (buildX64
				          value: 'stencil_ok_xmm4_simd'
				          value: #[
						          16r66 16r0F 16r3A 16r21 16rC4 16r00
						          16r66 16r0F 16r3A 16r21 16rE0 16r00
						          16rF3 16r0F 16r7E 16rC4
						          16rF3 16r0F 16r7E 16rE0
						          16r66 16r0F 16r38 16r00 16rE4 ])
		         annotateMachineCode: true.
	self assert: (okHdr includesSubstring: 'llvmir_x86_64_stencil_ok_xmm4_simd_code').

	"Memory [%rsp] operands on insertps / F3 0F 7E movq and GPR destination on 66 48 0F 7E movq %xmm0, %rsp must fail"
	{
		#[ 16r66 16r0F 16r3A 16r21 16r04 16r24 16r00 ].
		#[ 16rF3 16r0F 16r7E 16r04 16r24 ].
		#[ 16r66 16r48 16r0F 16r7E 16rC4 ] } do: [ :badSimdRsp |
		self
			assertErrorSubstring: 'RSB safety violation in x86-64 stencil'
			in: [
				LLVMElf64StencilExtractor
					extractFromObjectBytes: (buildX64 value: 'stencil_bad_simd_rsp' value: badSimdRsp)
					annotateMachineCode: true ] ]
]
