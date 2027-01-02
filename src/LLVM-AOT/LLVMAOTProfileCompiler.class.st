"
I compile a batch of live `CompiledMethod`s (or method specs / Pass 3 AOT profile dictionary entries resolved against the live image) into a single complete, `opt`-verifiable Pass 3 Offline Whole-Method AOT LLVM IR module string (`llvmir_pass3_aot.ll`) matching `pharo-vm`'s CMake Pass-3 contract across `x86_64`, `aarch64`, and `wasm64`.

Usage:
```smalltalk
ir := LLVMAOTProfileCompiler
    compileMethods: { Integer >> #gcd:. Point >> #+ }
    targetLayout: (LLVMTargetLayout forArch: #aarch64 os: #linux withJIT: true address32: false).

ir := LLVMAOTProfileCompiler
    compileProfileDictionary: exporter toProfileDictionary
    targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT.
```
"
Class {
	#name : 'LLVMAOTProfileCompiler',
	#superclass : 'Object',
	#instVars : [
		'targetLayout',
		'options',
		'preserveMostColdHelpers',
		'compiledEntries',
		'skipped',
		'irString'
	],
	#category : 'LLVM-AOT',
	#package : 'LLVM-AOT'
}

{ #category : 'constants' }
LLVMAOTProfileCompiler class >> maxEntries [
	"Hard upper bound on Pass 3 AOT table entries matching compile-time table & chunk budget."

	^ 512
]

{ #category : 'compiling' }
LLVMAOTProfileCompiler class >> compileMethods: aCollection targetLayout: aTargetLayout [

	^ self
		  compileMethods: aCollection
		  targetLayout: aTargetLayout
		  options: nil
]

{ #category : 'compiling' }
LLVMAOTProfileCompiler class >> compileMethods: aCollection targetLayout: aTargetLayout options: optionsOrNil [

	^ self new
		  targetLayout: aTargetLayout;
		  options: optionsOrNil;
		  compileMethods: aCollection
]

{ #category : 'compiling' }
LLVMAOTProfileCompiler class >> compileProfileDictionary: aProfileDictionary targetLayout: aTargetLayout [

	^ self
		  compileProfileDictionary: aProfileDictionary
		  targetLayout: aTargetLayout
		  options: nil
]

{ #category : 'compiling' }
LLVMAOTProfileCompiler class >> compileProfileDictionary: aProfileDictionary targetLayout: aTargetLayout options: optionsOrNil [

	^ self new
		  targetLayout: aTargetLayout;
		  options: optionsOrNil;
		  compileProfileDictionary: aProfileDictionary
]

{ #category : 'compiling' }
LLVMAOTProfileCompiler class >> compileProfileExporter: anExporter targetLayout: aTargetLayout [

	^ self
		  compileProfileExporter: anExporter
		  targetLayout: aTargetLayout
		  options: nil
]

{ #category : 'compiling' }
LLVMAOTProfileCompiler class >> compileProfileExporter: anExporter targetLayout: aTargetLayout options: optionsOrNil [

	^ self new
		  targetLayout: aTargetLayout;
		  options: optionsOrNil;
		  compileProfileExporter: anExporter
]

{ #category : 'compiling' }
LLVMAOTProfileCompiler class >> compileProfileJSON: aJSONString targetLayout: aTargetLayout [

	^ self
		  compileProfileJSON: aJSONString
		  targetLayout: aTargetLayout
		  options: nil
]

{ #category : 'compiling' }
LLVMAOTProfileCompiler class >> compileProfileJSON: aJSONString targetLayout: aTargetLayout options: optionsOrNil [

	^ self new
		  targetLayout: aTargetLayout;
		  options: optionsOrNil;
		  compileProfileJSON: aJSONString
]

{ #category : 'private - helpers' }
LLVMAOTProfileCompiler >> activeTargetString [

	^ self effectiveTargetLayout isWasm
		  ifTrue: [ 'wasm' ]
		  ifFalse: [ 'native' ]
]

{ #category : 'private - lowering' }
LLVMAOTProfileCompiler >> appendEntry: rec toModuleStream: s separator: sepString useJit: useJit [

	| mid blen mflags jitE0Sym pinFlag |
	mid := rec at: #id.
	blen := (rec at: #bytecodes) size.
	mflags := rec at: #flags.
	pinFlag := (mflags bitAnd: 8) ~= 0
		           ifTrue: [ 1 ]
		           ifFalse: [ 0 ].
	jitE0Sym := useJit
		            ifTrue: [ '@llvmir_aot_e0_' , mid ]
		            ifFalse: [ 'null' ].
	s nextPutAll: '  %struct.LLVMIRAotEntry { i64 '.
	s nextPutAll: (self signedI64String: (rec at: #fnv1a64)).
	s nextPutAll: ', i64 '.
	s nextPutAll: (self signedI64String: (rec at: #headerOop)).
	s nextPutAll: ', i32 '; print: blen.
	s nextPutAll: ', i32 '; print: mflags.
	s nextPutAll: ', ptr @llvmir_aot_bc_'; nextPutAll: mid.
	s nextPutAll: ', ptr @llvmir_aot_fn_'; nextPutAll: mid.
	s nextPutAll: ', ptr '; nextPutAll: jitE0Sym.
	s nextPutAll: ' }'; nextPutAll: sepString.
	s nextPutAll: ' ; pin='; print: pinFlag; lf
]

{ #category : 'private - metadata' }
LLVMAOTProfileCompiler >> annotateMethodDebugInfo: mIr fnName: fnName displayName: displayName methodLine: methodLine intoMetadataNodes: mdNodes [
	"Attach LLVM DWARF !DISubprogram + per-bytecode-PC !DILocation metadata to @fnName (matching _annotate_method_debug_info in lower_pass3_aot.py)."

	| spId escDisp escLink locCache getLoc lines out inFn inSwitch curLine fnHdrNeedle lf |
	spId := mdNodes size.
	escDisp := LLVMIRPrinter escapeIRString: displayName.
	escLink := LLVMIRPrinter escapeIRString: fnName.
	mdNodes add:
		'distinct !DISubprogram(name: "' , escDisp , '", linkageName: "' , escLink
		, '", scope: !2, file: !2, line: ' , methodLine asString
		, ', type: !4, scopeLine: ' , methodLine asString
		, ', flags: DIFlagPrototyped, spFlags: DISPFlagLocalToUnit | DISPFlagDefinition | DISPFlagOptimized, unit: !3)'.

	locCache := Dictionary new.
	getLoc := [ :lineNo |
	          locCache at: lineNo ifAbsentPut: [
		          | lid |
		          lid := mdNodes size.
		          mdNodes add:
			          '!DILocation(line: ' , lineNo asString , ', column: 1, scope: !' , spId asString , ')'.
		          lid ] ].

	lf := Character lf.
	lines := self splitLinesLF: mIr.
	out := WriteStream on: (String new: mIr size + 256).
	inFn := false.
	inSwitch := false.
	curLine := 1.
	fnHdrNeedle := '@' , (LLVMIRPrinter formatIdentifier: fnName) , '('.

	lines do: [ :ln |
		| s handled |
		s := ln trimBoth.
		handled := false.
		inFn ifFalse: [
			((s beginsWith: 'define ') and: [ (s includesSubstring: fnHdrNeedle) and: [ s endsWith: '{' ] ])
				ifTrue: [
					| prefix |
					inFn := true.
					curLine := 1.
					prefix := (ln copyFrom: 1 to: ln size - 1) trimRight.
					out nextPutAll: prefix; nextPutAll: ' !dbg !'; print: spId; nextPutAll: ' {'; nextPut: lf ]
				ifFalse: [ out nextPutAll: ln; nextPut: lf ].
			handled := true ].

		(handled not and: [ s = '}' ]) ifTrue: [
			inFn := false.
			inSwitch := false.
			out nextPutAll: ln; nextPut: lf.
			handled := true ].

		(handled not and: [ s isEmpty or: [ s beginsWith: ';' ] ]) ifTrue: [
			out nextPutAll: ln; nextPut: lf.
			handled := true ].

		(handled not and: [ (ln beginsWith: ' ') not and: [ s endsWith: ':' ] ]) ifTrue: [
			(self extractPcFromLabelLine: s) ifNotNil: [ :pcVal |
				curLine := pcVal + 1 ].
			out nextPutAll: ln; nextPut: lf.
			handled := true ].

		(handled not and: [ inSwitch ]) ifTrue: [
			s = ']'
				ifTrue: [
					| lid |
					inSwitch := false.
					lid := getLoc value: curLine.
					out nextPutAll: ln; nextPutAll: ', !dbg !'; print: lid; nextPut: lf ]
				ifFalse: [ out nextPutAll: ln; nextPut: lf ].
			handled := true ].

		(handled not and: [ (s beginsWith: 'switch ') and: [ s endsWith: '[' ] ]) ifTrue: [
			inSwitch := true.
			out nextPutAll: ln; nextPut: lf.
			handled := true ].

		handled ifFalse: [
			| lid |
			lid := getLoc value: curLine.
			out nextPutAll: ln; nextPutAll: ', !dbg !'; print: lid; nextPut: lf ] ].

	^ out contents
]

{ #category : 'private - lowering' }
LLVMAOTProfileCompiler >> assembleModuleIRFromBatch: batch [

	| bloomInfo s |
	bloomInfo := self computeBloomWordsForEntries: compiledEntries.
	s := WriteStream on: (String new: 4096).
	self writeModuleHeaderFromBatch: batch on: s.
	self writeModuleSectionsFromBatch: batch on: s.
	self
		writeAotTableWithBloomWords: bloomInfo first
		maxBcLen: bloomInfo second
		useJit: (batch at: #useJit)
		on: s.
	self
		writeModuleMetadataNodes: (batch at: #mergedMetadataNodes)
		debugInfo: (batch at: #debugInfo)
		on: s.
	^ s contents
]

{ #category : 'private - helpers' }
LLVMAOTProfileCompiler >> buildEntry0StubNamed: mid callingConvention: ccString [

	| s |
	s := WriteStream on: (String new: 256).
	s nextPutAll: 'define internal '; nextPutAll: ccString.
	s nextPutAll: ' i64 @llvmir_aot_e0_'; nextPutAll: mid.
	s nextPutAll: '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'; lf.
	s nextPutAll: 'entry:'; lf.
	s nextPutAll: '  %r = musttail call '; nextPutAll: ccString.
	s nextPutAll: ' i64 @llvmir_aot_exec_e0(ptr %vm, ptr @llvmir_aot_fn_'; nextPutAll: mid.
	s nextPutAll: ', ptr %sp, ptr %fp, i64 0, i64 %method)'; lf.
	s nextPutAll: '  ret i64 %r'; lf.
	s nextPut: $}; lf.
	^ s contents
]

{ #category : 'private - lowering' }
LLVMAOTProfileCompiler >> collectFromModule: mod expectedFnName: expectedFnName intoBatch: batch [

	| isWasm idMap emittedFnNames sharedHelpers methodFunctions |
	isWasm := (batch at: #layout) isWasm.
	mod globals do: [ :gLine |
		self
			registerUniqueLine: gLine
			into: (batch at: #globalDecls)
			seen: (batch at: #seenGlobals) ].
	mod declarations do: [ :dLine |
		self
			registerUniqueLine: (isWasm
					 ifTrue: [ self stripNoUnwindFromDeclLine: dLine ]
					 ifFalse: [ dLine ])
			into: (batch at: #fnDecls)
			seen: (batch at: #seenDecls) ].

	idMap := self mergeMetadataFromModule: mod into: (batch at: #mergedMetadataNodes).
	emittedFnNames := batch at: #emittedFnNames.
	sharedHelpers := batch at: #sharedHelperStrings.
	methodFunctions := batch at: #methodFunctionStrings.

	mod functions do: [ :fn |
		| fnName rendered |
		fnName := fn name.
		fnName = expectedFnName
			ifTrue: [
				(emittedFnNames includes: fnName) ifTrue: [
					self error: 'Duplicate lowered AOT function name: ' , fnName ].
				emittedFnNames add: fnName.
				rendered := self
					            printFunction: fn
					            remappingMetadataWith: idMap
					            stripNoUnwind: isWasm.
				methodFunctions add: rendered ]
			ifFalse: [
				(emittedFnNames includes: fnName) ifFalse: [
					emittedFnNames add: fnName.
					rendered := self
						            printFunction: fn
						            remappingMetadataWith: idMap
						            stripNoUnwind: isWasm.
					sharedHelpers add: rendered ] ] ]
]

{ #category : 'compiling' }
LLVMAOTProfileCompiler >> compileItems: aCollection defaultFilterByTarget: defaultFilterBool [

	^ self
		  compileItems: aCollection
		  defaultFilterByTarget: defaultFilterBool
		  defaultDeduplicate: true
		  strictProfileMode: false
]

{ #category : 'compiling' }
LLVMAOTProfileCompiler >> compileItems: aCollection defaultFilterByTarget: defaultFilterBool defaultDeduplicate: defaultDeduplicateBool strictProfileMode: strictProfileBool [

	| batch filterByTarget skipMissing maxEntries deduplicate skipUnsupported preSeenKeys resolvedSpecs |
	batch := self
		         newBatchStateWithDefaultDeduplicate: defaultDeduplicateBool
		         strictProfileMode: strictProfileBool.
	filterByTarget := (self optionAt: #filterByTarget ifAbsent: [ defaultFilterBool ]) == true.
	skipMissing := (self optionAt: #skipMissing ifAbsent: [ false ]) == true.
	maxEntries := batch at: #maxEntries.
	deduplicate := batch at: #deduplicate.
	skipUnsupported := batch at: #skipUnsupported.

	compiledEntries := OrderedCollection new.
	skipped := OrderedCollection new.
	preSeenKeys := Set new.
	resolvedSpecs := OrderedCollection new.

	aCollection do: [ :item |
		| spec keep |
		spec := self
			        resolveEntrySpecFromItem: item
			        filterByTarget: filterByTarget
			        skipMissing: skipMissing
			        batch: batch.
		spec ifNotNil: [
			keep := true.
			deduplicate ifTrue: [
				| method |
				method := spec at: #method.
				(method isCompiledMethod or: [ method isKindOf: LLVMAOTMethodSpec ]) ifTrue: [
					| hd bc dedupKey |
					hd := (method isKindOf: LLVMAOTMethodSpec)
						      ifTrue: [ method headerOop ]
						      ifFalse: [ LLVMAOTFrameModel headerOopForMethod: method ].
					bc := self bytecodesOfMethodOrSpec: method.
					dedupKey := hd -> bc.
					(preSeenKeys includes: dedupKey)
						ifTrue: [ keep := false ]
						ifFalse: [ preSeenKeys add: dedupKey ] ] ].
			keep ifTrue: [
				(skipUnsupported not and: [ resolvedSpecs size >= maxEntries ]) ifTrue: [
					self error:
						'Pass 3 AOT entry limit (' , maxEntries asString , ') exceeded at '
						, (spec at: #displayName) ].
				resolvedSpecs add: spec ] ] ].

	self seedHeaderDeclsIntoBatch: batch.
	self seedSharedPass3HelpersIntoBatch: batch.

	resolvedSpecs do: [ :spec |
		self lowerAndAppendSpec: spec intoBatch: batch ].

	irString := self assembleModuleIRFromBatch: batch.
	^ irString
]

{ #category : 'compiling' }
LLVMAOTProfileCompiler >> compileMethods: aCollection [

	^ self
		  compileItems: aCollection
		  defaultFilterByTarget: false
		  defaultDeduplicate: true
		  strictProfileMode: false
]

{ #category : 'compiling' }
LLVMAOTProfileCompiler >> compileMethods: aCollection targetLayout: aTargetLayout [

	^ self
		  compileMethods: aCollection
		  targetLayout: aTargetLayout
		  options: nil
]

{ #category : 'compiling' }
LLVMAOTProfileCompiler >> compileMethods: aCollection targetLayout: aTargetLayout options: optionsOrNil [

	self targetLayout: aTargetLayout.
	self options: optionsOrNil.
	^ self compileMethods: aCollection
]

{ #category : 'compiling' }
LLVMAOTProfileCompiler >> compileProfileDictionary: aProfileDictionary [

	| fmt rawMethods |
	(aProfileDictionary isKindOf: LLVMAOTProfileExporter) ifTrue: [
		^ self compileProfileExporter: aProfileDictionary ].
	aProfileDictionary isDictionary ifFalse: [
		self error: 'Expected a Pass 3 AOT profile Dictionary' ].
	(aProfileDictionary includesKey: 'format_version') ifTrue: [
		fmt := aProfileDictionary at: 'format_version'.
		((fmt isKindOf: Boolean) not and: [ fmt isInteger and: [ fmt = 1 ] ]) ifFalse: [
			self error: 'Unsupported AOT profile format_version: ' , fmt printString ] ].
	rawMethods := aProfileDictionary
		              at: 'methods'
		              ifAbsent: [ self error: 'AOT profile dictionary missing "methods" array' ].
	(rawMethods isCollection and: [
		 rawMethods isSequenceable and: [
			 rawMethods isString not and: [ (rawMethods isKindOf: ByteArray) not ] ] ])
		ifFalse: [ self error: 'AOT profile "methods" field must be an array' ].
	^ self
		  compileItems: rawMethods
		  defaultFilterByTarget: true
		  defaultDeduplicate: false
		  strictProfileMode: true
]

{ #category : 'compiling' }
LLVMAOTProfileCompiler >> compileProfileDictionary: aProfileDictionary targetLayout: aTargetLayout [

	^ self
		  compileProfileDictionary: aProfileDictionary
		  targetLayout: aTargetLayout
		  options: nil
]

{ #category : 'compiling' }
LLVMAOTProfileCompiler >> compileProfileDictionary: aProfileDictionary targetLayout: aTargetLayout options: optionsOrNil [

	self targetLayout: aTargetLayout.
	self options: optionsOrNil.
	^ self compileProfileDictionary: aProfileDictionary
]

{ #category : 'compiling' }
LLVMAOTProfileCompiler >> compileProfileExporter: anExporter [

	^ self
		  compileItems: anExporter entries
		  defaultFilterByTarget: true
		  defaultDeduplicate: false
		  strictProfileMode: true
]

{ #category : 'compiling' }
LLVMAOTProfileCompiler >> compileProfileExporter: anExporter targetLayout: aTargetLayout options: optionsOrNil [

	self targetLayout: aTargetLayout.
	self options: optionsOrNil.
	^ self compileProfileExporter: anExporter
]

{ #category : 'compiling' }
LLVMAOTProfileCompiler >> compileProfileJSON: aJSONString [

	| dict |
	dict := LLVMAOTProfileAuditor parseJSONString: aJSONString.
	^ self compileProfileDictionary: dict
]

{ #category : 'compiling' }
LLVMAOTProfileCompiler >> compileProfileJSON: aJSONString targetLayout: aTargetLayout options: optionsOrNil [

	self targetLayout: aTargetLayout.
	self options: optionsOrNil.
	^ self compileProfileJSON: aJSONString
]

{ #category : 'accessing' }
LLVMAOTProfileCompiler >> compiledEntries [

	^ compiledEntries ifNil: [ #(  ) ]
]

{ #category : 'private - bloom' }
LLVMAOTProfileCompiler >> computeBloomWordsForEntries: entryRecords [
	"Exact 1024-bit Bloom filter formula matching lower_pass3_aot.py:11760-11777."

	| words u64Mask maxBcLen |
	words := Array new: 16 withAll: 0.
	maxBcLen := 0.
	u64Mask := 16rFFFFFFFFFFFFFFFF.
	entryRecords do: [ :rec |
		| bc blen hdU b0 bk bb1 bb2 w1Idx w2Idx |
		bc := rec at: #bytecodes.
		blen := bc size.
		blen > maxBcLen ifTrue: [ maxBcLen := blen ].
		hdU := (rec at: #headerOop) bitAnd: u64Mask.
		b0 := blen > 0
			      ifTrue: [ bc at: 1 ]
			      ifFalse: [ 0 ].
		bk := ((hdU bitXor: (blen bitShift: 32)) bitXor: (b0 bitShift: 48)) bitAnd: u64Mask.
		bb1 := ((bk * 16r9E3779B97F4A7C15) bitAnd: u64Mask) bitShift: -54.
		bb2 := (((bk bitXor: (bk bitShift: -29)) * 16rBF58476D1CE4E5B9) bitAnd: u64Mask) bitShift: -54.
		w1Idx := (bb1 bitShift: -6) + 1.
		w2Idx := (bb2 bitShift: -6) + 1.
		words
			at: w1Idx
			put: ((words at: w1Idx) bitOr: (1 bitShift: (bb1 bitAnd: 63))).
		words
			at: w2Idx
			put: ((words at: w2Idx) bitOr: (1 bitShift: (bb2 bitAnd: 63))) ].
	^ { words. maxBcLen }
]

{ #category : 'private - lowering' }
LLVMAOTProfileCompiler >> computeEntryFlagsFromArtifact: artifact batch: batch [

	| pinPolicy pinJit |
	pinPolicy := batch at: #pinPolicy.
	pinJit := false.
	(batch at: #useJit) ifTrue: [
		pinPolicy == #auto ifTrue: [ pinJit := (artifact flags bitAnd: 8) ~= 0 ].
		pinPolicy == #m6 ifTrue: [ pinJit := (artifact flags bitAnd: 2) ~= 0 ] ].
	^ (artifact flags bitAnd: 7 + 64) bitOr: (pinJit
		   ifTrue: [ 8 ]
		   ifFalse: [ 0 ])
]

{ #category : 'private - helpers' }
LLVMAOTProfileCompiler >> defaultDataLayoutForTriple: aTripleString [

	| lower |
	lower := aTripleString asString asLowercase.
	(lower includesSubstring: 'wasm') ifTrue: [
		^ 'e-m:e-p:64:64-p10:8:8-p20:8:8-i64:64-i128:128-f128:64-n32:64-S128-ni:1:10:20' ].
	(LLVMTargetLayout isAArch64Triple: lower) ifTrue: [
		((lower includesSubstring: 'apple') or: [ lower includesSubstring: 'darwin' ])
			ifTrue: [ ^ 'e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32' ].
		^ 'e-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32' ].
	((lower includesSubstring: 'apple') or: [ lower includesSubstring: 'darwin' ]) ifTrue: [
		^ 'e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128' ].
	^ 'e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128'
]

{ #category : 'private - helpers' }
LLVMAOTProfileCompiler >> effectiveDataLayoutFor: layout triple: tripleString [

	^ layout targetDataLayout ifNil: [
		  self defaultDataLayoutForTriple: tripleString ]
]

{ #category : 'private - helpers' }
LLVMAOTProfileCompiler >> effectivePreserveMostColdHelpersFor: layout [
	"Resolve whether the 7 AOT-only cold runtime helpers emit preserve_mostcc in this offline batch.
	 Always false on WebAssembly. Otherwise checks explicit instVar -> options #preserveMostColdHelpers -> AOT_PRESERVE_MOST env var ('0'/'1') -> layout preserveMostColdHelpers."

	| optVal envVal |
	layout isWasm ifTrue: [ ^ false ].
	preserveMostColdHelpers ifNotNil: [ ^ preserveMostColdHelpers == true ].
	optVal := self optionAt: #preserveMostColdHelpers ifAbsent: [ nil ].
	optVal ifNotNil: [ ^ optVal == true ].
	envVal := [ OSEnvironment current at: 'AOT_PRESERVE_MOST' ifAbsent: [ nil ] ]
		          on: Error
		          do: [ :ignore | nil ].
	(envVal notNil and: [ envVal isNotEmpty ]) ifTrue: [
		envVal = '0' ifTrue: [ ^ false ].
		envVal = '1' ifTrue: [ ^ true ] ].
	^ layout preserveMostColdHelpers == true
]

{ #category : 'private - helpers' }
LLVMAOTProfileCompiler >> effectiveTargetLayout [

	^ targetLayout ifNil: [ LLVMTargetLayout defaultOffline ]
]

{ #category : 'private - helpers' }
LLVMAOTProfileCompiler >> effectiveTargetTripleFor: layout [

	layout targetTriple ifNotNil: [ :tr | ^ tr ].
	layout isWasm ifTrue: [ ^ 'wasm64-unknown-emscripten' ].
	^ 'x86_64-unknown-linux-gnu'
]

{ #category : 'private - helpers' }
LLVMAOTProfileCompiler >> bytecodesOfMethodOrSpec: aMethodOrSpec [

	(aMethodOrSpec isKindOf: LLVMAOTMethodSpec) ifTrue: [
		^ aMethodOrSpec bytecodes ].
	^ self extractBytecodesFromMethod: aMethodOrSpec
]

{ #category : 'private - helpers' }
LLVMAOTProfileCompiler >> extractBytecodesFromMethod: aCompiledMethod [

	| start end bc |
	start := aCompiledMethod initialPC.
	end := aCompiledMethod endPC.
	end < start ifTrue: [ ^ #[  ] ].
	bc := ByteArray new: end - start + 1.
	start to: end do: [ :i |
		bc at: i - start + 1 put: (aCompiledMethod at: i) ].
	^ bc
]

{ #category : 'private - resolution' }
LLVMAOTProfileCompiler >> extractOverridesFromMethodSpec: aMethodSpec [

	| overrides |
	overrides := Dictionary new.
	aMethodSpec specializations isNotEmpty ifTrue: [
		overrides at: #specializations put: aMethodSpec specializations ].
	aMethodSpec unroll ifNotNil: [ :u |
		overrides at: #unroll put: u ].
	aMethodSpec vectorize ifTrue: [
		overrides at: #vectorize put: true ].
	aMethodSpec knownSendMap isNotEmpty ifTrue: [
		overrides at: #knownSendMap put: aMethodSpec knownSendMap ].
	^ overrides
]

{ #category : 'private - resolution' }
LLVMAOTProfileCompiler >> extractOverridesFromRecord: record [

	| overrides |
	overrides := Dictionary new.
	(record includesKey: 'specializations') ifTrue: [
		(record at: 'specializations') ifNotNil: [ :specs |
			overrides at: #specializations put: specs ] ].
	(record includesKey: 'aot_unroll') ifTrue: [
		(record at: 'aot_unroll') ifNotNil: [ :u |
			overrides at: #unroll put: u ] ].
	(record includesKey: 'aot_vectorize') ifTrue: [
		overrides at: #vectorize put: ((record at: 'aot_vectorize') == true) ].
	(record includesKey: 'known_send_literals') ifTrue: [
		(record at: 'known_send_literals') ifNotNil: [ :ksels |
			(ksels isCollection and: [ ksels isSequenceable and: [ ksels isString not ] ]) ifTrue: [
				| kMap ok |
				kMap := Dictionary new.
				ok := true.
				ksels do: [ :pair |
					ok ifTrue: [
						(pair isCollection and: [
							 pair isSequenceable and: [
								 pair isString not and: [
									 pair size = 2 and: [
										 (pair first isKindOf: Boolean) not and: [
											 pair first isInteger and: [ pair second isString ] ] ] ] ] ])
							ifTrue: [
								| idx selSym kindPair |
								idx := pair first.
								selSym := Symbol findInterned: pair second.
								kindPair := selSym ifNotNil: [ LLVMAOTRuntimeABI knownSendKindForSelector: selSym ].
								(kindPair notNil and: [ (kMap includesKey: idx) not or: [ (kMap at: idx) = pair second ] ])
									ifTrue: [ kMap at: idx put: pair second ]
									ifFalse: [ ok := false ] ]
							ifFalse: [ ok := false ] ] ].
				ok ifTrue: [ overrides at: #knownSendMap put: kMap ] ] ] ].
	^ overrides
]

{ #category : 'private - metadata' }
LLVMAOTProfileCompiler >> extractPcFromLabelLine: aLabelString [
	"Parse PC integer from `pc_<N>_...:` or `v<K>_pc_<N>_...:` label line, or return nil."

	| s idx digStart digEnd |
	aLabelString isEmpty ifTrue: [ ^ nil ].
	s := (aLabelString endsWith: ':')
		     ifTrue: [ aLabelString allButLast ]
		     ifFalse: [ aLabelString ].
	idx := 1.
	(s size >= 4 and: [ s first = $v ]) ifTrue: [
		| j |
		j := 2.
		[ j <= s size and: [ (s at: j) codePoint between: 48 and: 57 ] ] whileTrue: [
			j := j + 1 ].
		(j > 2 and: [ j <= s size and: [ (s at: j) = $_ ] ]) ifTrue: [
			idx := j + 1 ] ].
	((idx + 2 <= s size) and: [ (s copyFrom: idx to: idx + 2) = 'pc_' ]) ifFalse: [ ^ nil ].
	digStart := idx + 3.
	digEnd := digStart.
	[ digEnd <= s size and: [ (s at: digEnd) codePoint between: 48 and: 57 ] ] whileTrue: [
		digEnd := digEnd + 1 ].
	(digEnd > digStart and: [ digEnd <= s size and: [ (s at: digEnd) = $_ ] ]) ifFalse: [ ^ nil ].
	^ (s copyFrom: digStart to: digEnd - 1) asInteger
]

{ #category : 'private - helpers' }
LLVMAOTProfileCompiler >> extractQuotedStringAfter: prefixString inLine: aLineString [

	| trimmed start end |
	trimmed := aLineString trimBoth.
	(trimmed beginsWith: prefixString) ifFalse: [ ^ nil ].
	start := prefixString size + 1.
	end := trimmed indexOf: $" startingAt: start.
	end = 0 ifTrue: [ ^ nil ].
	^ trimmed copyFrom: start to: end - 1
]

{ #category : 'private - helpers' }
LLVMAOTProfileCompiler >> extractSymbolTokenFromLine: aLineString [
	"Extract the leading `@name` or `@""quoted""` global/function symbol token from an LLVM IR declaration line."

	| n atPos i ch |
	n := aLineString size.
	atPos := aLineString indexOf: $@.
	atPos = 0 ifTrue: [ ^ nil ].
	(atPos < n and: [ (aLineString at: atPos + 1) = $" ]) ifTrue: [
		i := atPos + 2.
		[ i <= n ] whileTrue: [
			ch := aLineString at: i.
			ch = $" ifTrue: [ ^ aLineString copyFrom: atPos to: i ].
			(ch = $\ and: [ i < n ]) ifTrue: [ i := i + 1 ].
			i := i + 1 ].
		^ aLineString copyFrom: atPos to: n ].
	i := atPos + 1.
	[ i <= n and: [
		ch := aLineString at: i.
		ch isAlphaNumeric or: [ '$_.-' includes: ch ] ] ] whileTrue: [
		i := i + 1 ].
	^ aLineString copyFrom: atPos to: i - 1
]

{ #category : 'initialization' }
LLVMAOTProfileCompiler >> initialize [

	super initialize.
	preserveMostColdHelpers := nil.
	compiledEntries := OrderedCollection new.
	skipped := OrderedCollection new.
	irString := nil
]

{ #category : 'accessing' }
LLVMAOTProfileCompiler >> irString [

	^ irString
]

{ #category : 'private - helpers' }
LLVMAOTProfileCompiler >> isValidMethodId: aString [

	(aString isString and: [ aString isNotEmpty ]) ifFalse: [ ^ false ].
	^ aString allSatisfy: [ :ch |
		  (ch isAlphaNumeric and: [ ch codePoint < 128 ]) or: [ ch = $_ ] ]
]

{ #category : 'private - lowering' }
LLVMAOTProfileCompiler >> lowerAndAppendSpec: spec intoBatch: batch [

	| method displayName bc dedupKey mid lowering artifact entryRec |
	method := spec at: #method.
	displayName := spec at: #displayName.

	(batch at: #deduplicate) ifTrue: [
		(method isCompiledMethod or: [ method isKindOf: LLVMAOTMethodSpec ]) ifTrue: [
			| hd |
			hd := (method isKindOf: LLVMAOTMethodSpec)
				      ifTrue: [ method headerOop ]
				      ifFalse: [ LLVMAOTFrameModel headerOopForMethod: method ].
			bc := self bytecodesOfMethodOrSpec: method.
			dedupKey := hd -> bc.
			((batch at: #seenKeys) includes: dedupKey) ifTrue: [ ^ self ] ] ].

	mid := self nextMethodIdForSpec: spec intoBatch: batch.
	lowering := self newLoweringForMethodId: mid overrides: (spec at: #overrides) batch: batch.

	artifact := [ lowering lowerMethod: method ]
		            on: LLVMOrcUnsupportedMethod
		            do: [ :ex |
			            (batch at: #skipUnsupported)
				            ifTrue: [
					            skipped add: method -> (ex messageText ifNil: [ 'unsupported method' ]).
					            ^ self ]
				            ifFalse: [ ex pass ] ].

	bc ifNil: [ bc := self bytecodesOfMethodOrSpec: method ].
	dedupKey ifNil: [ dedupKey := artifact headerOop -> bc ].
	(batch at: #seenKeys) add: dedupKey.
	(batch at: #seenIds) add: mid.

	self
		collectFromModule: artifact module
		expectedFnName: artifact functionName
		intoBatch: batch.

	(batch at: #debugInfo) ifTrue: [
		| mFuncs annotated |
		mFuncs := batch at: #methodFunctionStrings.
		annotated := self
			             annotateMethodDebugInfo: mFuncs last
			             fnName: artifact functionName
			             displayName: displayName
			             methodLine: compiledEntries size + 1
			             intoMetadataNodes: (batch at: #mergedMetadataNodes).
		mFuncs at: mFuncs size put: annotated ].

	(batch at: #useJit) ifTrue: [
		(batch at: #methodFunctionStrings) add:
			(self buildEntry0StubNamed: mid callingConvention: (batch at: #cc)) ].

	entryRec := Dictionary new.
	entryRec at: #id put: mid.
	entryRec at: #name put: displayName.
	entryRec at: #method put: method.
	entryRec at: #headerOop put: artifact headerOop.
	entryRec at: #fnv1a64 put: artifact fnv1a64.
	entryRec at: #bytecodes put: bc.
	entryRec at: #flags put: (self computeEntryFlagsFromArtifact: artifact batch: batch).
	entryRec at: #functionName put: artifact functionName.
	compiledEntries add: entryRec
]

{ #category : 'private - metadata' }
LLVMAOTProfileCompiler >> mergeMetadataFromModule: aModule into: mergedMetadataNodes [
	"Remap all non-llvmir.aot.entries numbered metadata nodes from `aModule` into `mergedMetadataNodes` and answer `oldId -> newId`."

	| aotEntryIds rawNodes idMap allocatedOldIds |
	aotEntryIds := Set new.
	aModule namedMetadata do: [ :assoc |
		assoc key = 'llvmir.aot.entries' ifTrue: [
			aotEntryIds addAll: assoc value ] ].
	rawNodes := aModule metadataNodes.
	idMap := Dictionary new.
	allocatedOldIds := OrderedCollection new.
	0 to: rawNodes size - 1 do: [ :oldId |
		(aotEntryIds includes: oldId) ifFalse: [
			| content |
			content := rawNodes at: oldId + 1.
			content = '!{!"branch_weights", i32 2000, i32 1}'
				ifTrue: [ idMap at: oldId put: 0 ]
				ifFalse: [
					content = '!{!"branch_weights", i32 1, i32 2000}'
						ifTrue: [ idMap at: oldId put: 1 ]
						ifFalse: [
							| newId |
							newId := mergedMetadataNodes size.
							idMap at: oldId put: newId.
							allocatedOldIds add: oldId.
							mergedMetadataNodes add: nil ] ] ] ].
	allocatedOldIds do: [ :oldId |
		| newId rewritten |
		newId := idMap at: oldId.
		rewritten := self remapMetadataRefsIn: (rawNodes at: oldId + 1) using: idMap.
		mergedMetadataNodes at: newId + 1 put: rewritten ].
	^ idMap
]

{ #category : 'private - lowering' }
LLVMAOTProfileCompiler >> newBatchState [

	^ self
		  newBatchStateWithDefaultDeduplicate: true
		  strictProfileMode: false
]

{ #category : 'private - lowering' }
LLVMAOTProfileCompiler >> newBatchStateWithDefaultDeduplicate: defaultDeduplicateBool strictProfileMode: strictProfileBool [

	| layout batchLayout preserveMost useJit debugInfo headerPair mergedMd b |
	layout := self effectiveTargetLayout.
	(layout address32 and: [ layout isWasm not ]) ifTrue: [
		self error: 'address32 = true is only supported on WebAssembly targets' ].
	debugInfo := (self optionAt: #debugInfo ifAbsent: [ false ]) == true.
	(debugInfo and: [ layout isWasm ]) ifTrue: [
		self error: '--debug-info is native-only (use -DWASM_LLVM_IR_NAMES=ON for WebAssembly)' ].
	preserveMost := self effectivePreserveMostColdHelpersFor: layout.
	batchLayout := layout copy
		               preserveMostColdHelpers: preserveMost;
		               yourself.
	useJit := batchLayout hasJit and: [ batchLayout isWasm not ].
	headerPair := self resolveTargetTripleAndDataLayoutFor: batchLayout.

	mergedMd := OrderedCollection new.
	mergedMd add: '!{!"branch_weights", i32 2000, i32 1}'.
	mergedMd add: '!{!"branch_weights", i32 1, i32 2000}'.
	debugInfo ifTrue: [
		| rawProf profFile profDir |
		rawProf := (self optionAt: #profilePath ifAbsent: [ 'aot_profile.json' ]) asString.
		profFile := LLVMIRPrinter escapeIRString: rawProf asFileReference basename.
		profDir := LLVMIRPrinter escapeIRString:
			           (self optionAt: #debugDirectory ifAbsent: [ '.' ]) asString.
		mergedMd
			add: '!DIFile(filename: "' , profFile , '", directory: "' , profDir , '")';
			add: 'distinct !DICompileUnit(language: DW_LANG_C99, file: !2, producer: "Pharo LLVM-IR Pass 3 AOT", isOptimized: true, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)';
			add: '!DISubroutineType(types: !5)';
			add: '!{}';
			add: '!{i32 7, !"Dwarf Version", i32 4}';
			add: '!{i32 2, !"Debug Info Version", i32 3}' ].

	b := Dictionary new.
	b at: #layout put: batchLayout.
	b at: #preserveMostColdHelpers put: preserveMost.
	b at: #triple put: headerPair first.
	b at: #dataLayout put: headerPair second.
	b at: #useJit put: useJit.
	b at: #debugInfo put: debugInfo.
	b at: #strictProfileMode put: strictProfileBool == true.
	b at: #warningStream put: (self optionAt: #warningStream ifAbsent: [ nil ]).
	b at: #cc put: batchLayout callingConventionName.
	b at: #deduplicate put: ((self optionAt: #deduplicate ifAbsent: [ defaultDeduplicateBool ]) == true).
	b at: #skipUnsupported put: ((self optionAt: #skipUnsupported ifAbsent: [ false ]) == true).
	b at: #maxEntries put: self validatedMaxEntries.
	b at: #pinPolicy put: self validatedPinPolicy.
	b at: #forceBailSupport put: ((self optionAt: #forceBailSupport ifAbsent: [ false ]) == true).
	b at: #seenKeys put: Set new.
	b at: #seenIds put: Set new.
	b at: #seenProfileIds put: Set new.
	b at: #globalDecls put: OrderedCollection new.
	b at: #seenGlobals put: Set new.
	b at: #fnDecls put: OrderedCollection new.
	b at: #seenDecls put: Set new.
	b at: #sharedHelperStrings put: OrderedCollection new.
	b at: #methodFunctionStrings put: OrderedCollection new.
	b at: #mergedMetadataNodes put: mergedMd.
	b at: #emittedFnNames put: Set new.
	^ b
]

{ #category : 'private - lowering' }
LLVMAOTProfileCompiler >> newLoweringForMethodId: mid overrides: overrides batch: batch [

	| lowering |
	lowering := LLVMAOTSliceLowering new.
	lowering targetLayout: (batch at: #layout).
	lowering staticBatchMode: true.
	lowering forceBailSupport: (batch at: #forceBailSupport).
	lowering functionNameOverride: 'llvmir_aot_fn_' , mid.
	(overrides at: #specializations ifAbsent: [ nil ]) ifNotNil: [ :sp |
		lowering specializationsOverride: sp ].
	(overrides at: #unroll ifAbsent: [ nil ]) ifNotNil: [ :u |
		lowering unrollOverride: u ].
	(overrides at: #vectorize ifAbsent: [ nil ]) ifNotNil: [ :v |
		lowering vectorizeOverride: v ].
	(overrides at: #knownSendMap ifAbsent: [ nil ]) ifNotNil: [ :ksm |
		lowering knownSendMapOverride: ksm ].
	(overrides at: #picFeedback ifAbsent: [ nil ]) ifNotNil: [ :pf |
		lowering picFeedback: pf ].
	(overrides at: #speculativeEpoch ifAbsent: [ nil ]) ifNotNil: [ :ep |
		lowering speculativeEpoch: ep ].
	^ lowering
]

{ #category : 'private - lowering' }
LLVMAOTProfileCompiler >> nextMethodIdForSpec: spec intoBatch: batch [

	| maxEntries displayName mid |
	maxEntries := batch at: #maxEntries.
	displayName := spec at: #displayName.
	compiledEntries size >= maxEntries ifTrue: [
		self error:
			'Pass 3 AOT entry limit (' , maxEntries asString , ') exceeded at ' , displayName ].
	mid := (spec at: #id ifAbsent: [ nil ]) ifNil: [
		       LLVMAOTProfileExporter sanitizeIdFor: displayName index: compiledEntries size ].
	(self isValidMethodId: mid) ifFalse: [
		self error: 'Invalid Pass 3 AOT method id: ' , mid printString ].
	((batch at: #seenIds) includes: mid) ifTrue: [
		self error: 'Duplicate Pass 3 AOT method id: ' , mid ].
	^ mid
]

{ #category : 'private - helpers' }
LLVMAOTProfileCompiler >> optionAt: aKey ifAbsent: aBlock [

	options ifNil: [ ^ aBlock value ].
	^ options at: aKey ifAbsent: aBlock
]

{ #category : 'accessing' }
LLVMAOTProfileCompiler >> options [

	^ options
]

{ #category : 'accessing' }
LLVMAOTProfileCompiler >> options: aDictionaryOrNil [

	options := aDictionaryOrNil
]

{ #category : 'accessing' }
LLVMAOTProfileCompiler >> preserveMostColdHelpers [

	^ preserveMostColdHelpers
]

{ #category : 'accessing' }
LLVMAOTProfileCompiler >> preserveMostColdHelpers: aBooleanOrNil [

	preserveMostColdHelpers := aBooleanOrNil ifNotNil: [ aBooleanOrNil == true ]
]

{ #category : 'private - metadata' }
LLVMAOTProfileCompiler >> printFunction: anLLVMFunction remappingMetadataWith: idMap [

	^ self
		  printFunction: anLLVMFunction
		  remappingMetadataWith: idMap
		  stripNoUnwind: false
]

{ #category : 'private - metadata' }
LLVMAOTProfileCompiler >> printFunction: anLLVMFunction remappingMetadataWith: idMap stripNoUnwind: stripNoUnwindBool [

	| s attrs |
	s := WriteStream on: (String new: 512).
	s nextPutAll: 'define '.
	(anLLVMFunction linkage notNil and: [ anLLVMFunction linkage isNotEmpty ]) ifTrue: [
		s
			nextPutAll: anLLVMFunction linkage;
			space ].
	(anLLVMFunction callingConv notNil and: [ anLLVMFunction callingConv isNotEmpty ]) ifTrue: [
		s
			nextPutAll: anLLVMFunction callingConv;
			space ].
	s
		nextPutAll: anLLVMFunction returnType irString;
		nextPutAll: ' @';
		nextPutAll: (LLVMIRPrinter formatIdentifier: anLLVMFunction name);
		nextPut: $(.
	anLLVMFunction arguments withIndexDo: [ :arg :i |
		i > 1 ifTrue: [ s nextPutAll: ', ' ].
		s nextPutAll: arg typedParameterOperand ].
	s nextPut: $).
	attrs := anLLVMFunction attributes.
	(stripNoUnwindBool and: [ attrs notNil ]) ifTrue: [
		attrs := self stripNoUnwindFromAttributes: attrs ].
	(attrs notNil and: [ attrs isNotEmpty ]) ifTrue: [
		s
			space;
			nextPutAll: attrs ].
	s
		nextPutAll: ' {';
		lf.
	anLLVMFunction blocks do: [ :bb |
		s
			nextPutAll: (LLVMIRPrinter formatIdentifier: bb name);
			nextPut: $:;
			lf.
		bb instructions do: [ :ins |
			s
				nextPutAll: '  ';
				nextPutAll: (self remapMetadataRefsIn: ins using: idMap);
				lf ] ].
	s
		nextPut: $};
		lf.
	^ s contents
]

{ #category : 'private - helpers' }
LLVMAOTProfileCompiler >> registerUniqueLine: aLineString into: lineCollection seen: seenSet [

	| sym |
	sym := self extractSymbolTokenFromLine: aLineString.
	sym ifNil: [ ^ self ].
	(seenSet includes: sym) ifTrue: [ ^ self ].
	seenSet add: sym.
	lineCollection add: aLineString
]

{ #category : 'private - metadata' }
LLVMAOTProfileCompiler >> remapMetadataRefsIn: aString using: idMap [
	"Rewrite standalone `!<digits>` numbered metadata references outside double-quoted strings."

	| n out i inQuote |
	idMap isEmpty ifTrue: [ ^ aString ].
	(aString includes: $!) ifFalse: [ ^ aString ].
	n := aString size.
	out := WriteStream on: (String new: n).
	i := 1.
	inQuote := false.
	[ i <= n ] whileTrue: [
		| ch |
		ch := aString at: i.
		inQuote
			ifTrue: [
				out nextPut: ch.
				ch = $"
					ifTrue: [ inQuote := false ]
					ifFalse: [
						(ch = $\ and: [ i < n ]) ifTrue: [
							i := i + 1.
							out nextPut: (aString at: i) ] ].
				i := i + 1 ]
			ifFalse: [
				ch = $"
					ifTrue: [
						inQuote := true.
						out nextPut: ch.
						i := i + 1 ]
					ifFalse: [
						(self isMetadataRefAt: i in: aString size: n)
							ifTrue: [
								i := self
									     writeRemappedMetadataIdFrom: i
									     in: aString
									     size: n
									     using: idMap
									     on: out ]
							ifFalse: [
								out nextPut: ch.
								i := i + 1 ] ] ] ].
	^ out contents
]

{ #category : 'private - metadata' }
LLVMAOTProfileCompiler >> isMetadataRefAt: i in: aString size: n [

	| prev |
	(aString at: i) = $! ifFalse: [ ^ false ].
	i < n ifFalse: [ ^ false ].
	((aString at: i + 1) codePoint between: 48 and: 57) ifFalse: [ ^ false ].
	i = 1 ifTrue: [ ^ true ].
	prev := aString at: i - 1.
	^ (prev isAlphaNumeric or: [ '_.$' includes: prev ]) not
]

{ #category : 'private - metadata' }
LLVMAOTProfileCompiler >> writeRemappedMetadataIdFrom: startIndex in: aString size: n using: idMap on: out [

	| j oldId newId |
	j := startIndex + 1.
	[ j <= n and: [ (aString at: j) codePoint between: 48 and: 57 ] ] whileTrue: [
		j := j + 1 ].
	oldId := (aString copyFrom: startIndex + 1 to: j - 1) asInteger.
	newId := idMap at: oldId ifAbsent: [ oldId ].
	out
		nextPut: $!;
		print: newId.
	^ j
]

{ #category : 'private - resolution' }
LLVMAOTProfileCompiler >> resolveEntrySpecFromArray: anArray skipMissing: skipMissing [

	| clsName isClassSide selName cls selSym method |
	anArray size >= 3
		ifTrue: [
			clsName := anArray first.
			isClassSide := anArray second == true.
			selName := anArray third ]
		ifFalse: [
			anArray size = 2
				ifTrue: [
					clsName := anArray first.
					isClassSide := false.
					selName := anArray second ]
				ifFalse: [
					self error: 'Invalid method spec array: ' , anArray printString ] ].
	cls := Smalltalk globals at: clsName asSymbol ifAbsent: [ nil ].
	cls ifNotNil: [ isClassSide ifTrue: [ cls := cls classSide ] ].
	selSym := Symbol findInterned: selName asString.
	method := (cls notNil and: [ selSym notNil ])
		          ifTrue: [ cls compiledMethodAt: selSym ifAbsent: [ nil ] ]
		          ifFalse: [ nil ].
	method ifNil: [
		skipMissing
			ifTrue: [
				skipped add: anArray -> 'Method spec not found in live image'.
				^ nil ]
			ifFalse: [
				self error: 'Method spec not found in live image: ' , anArray printString ] ].
	^ Dictionary new
		  at: #method put: method;
		  at: #displayName put: (LLVMAOTProfileExporter methodDisplayNameFor: method);
		  at: #overrides put: Dictionary new;
		  yourself
]

{ #category : 'private - resolution' }
LLVMAOTProfileCompiler >> resolveEntrySpecFromAssociation: anAssociation skipMissing: skipMissing [

	| cls selSym method |
	anAssociation value isCompiledMethod ifTrue: [
		method := anAssociation value.
		^ Dictionary new
			  at: #method put: method;
			  at: #displayName put: (LLVMAOTProfileExporter methodDisplayNameFor: method);
			  at: #overrides put: Dictionary new;
			  yourself ].
	cls := anAssociation key isBehavior
		       ifTrue: [ anAssociation key ]
		       ifFalse: [ Smalltalk globals at: anAssociation key asSymbol ifAbsent: [ nil ] ].
	selSym := Symbol findInterned: anAssociation value asString.
	method := (cls notNil and: [ selSym notNil ])
		          ifTrue: [ cls compiledMethodAt: selSym ifAbsent: [ nil ] ]
		          ifFalse: [ nil ].
	method ifNil: [
		skipMissing
			ifTrue: [
				skipped add: anAssociation -> 'Association method not found in live image'.
				^ nil ]
			ifFalse: [
				self error: 'Association method not found in live image: ' , anAssociation printString ] ].
	^ Dictionary new
		  at: #method put: method;
		  at: #displayName put: (LLVMAOTProfileExporter methodDisplayNameFor: method);
		  at: #overrides put: Dictionary new;
		  yourself
]

{ #category : 'private - resolution' }
LLVMAOTProfileCompiler >> resolveEntrySpecFromDictionary: record filterByTarget: filterByTarget skipMissing: skipMissing [

	^ self
		  resolveEntrySpecFromDictionary: record
		  filterByTarget: filterByTarget
		  skipMissing: skipMissing
		  batch: nil
]

{ #category : 'private - resolution' }
LLVMAOTProfileCompiler >> resolveEntrySpecFromDictionary: record filterByTarget: filterByTarget skipMissing: skipMissing batch: batchOrNil [

	| isSerializedProfile recTarget name method aliases overrides spec |
	isSerializedProfile := (record includesKey: 'bytecodes') and: [
		                       record includesKey: 'header_oop' ].
	(isSerializedProfile or: [
		 batchOrNil notNil and: [ (batchOrNil at: #strictProfileMode) == true ] ])
		ifTrue: [
			| mSpec ws seenProfileIds |
			ws := batchOrNil ifNotNil: [ batchOrNil at: #warningStream ifAbsent: [ nil ] ].
			mSpec := LLVMAOTMethodSpec fromProfileRecord: record warningStream: ws.
			batchOrNil ifNotNil: [
				seenProfileIds := batchOrNil at: #seenProfileIds.
				(seenProfileIds includes: mSpec id) ifTrue: [
					self error: 'Duplicate AOT method id ' , mSpec id printString , ' in profile' ].
				seenProfileIds add: mSpec id ].
			(filterByTarget and: [
				 mSpec aotTarget ~= 'all' and: [ mSpec aotTarget ~= self activeTargetString ] ])
				ifTrue: [ ^ nil ].
			^ Dictionary new
				  at: #method put: mSpec;
				  at: #displayName put: mSpec name;
				  at: #id put: mSpec id;
				  at: #overrides put: (self extractOverridesFromMethodSpec: mSpec);
				  yourself ].

	recTarget := (record at: 'aot_target' ifAbsent: [ 'all' ]) asString asLowercase.
	(filterByTarget and: [
		 recTarget ~= 'all' and: [ recTarget ~= self activeTargetString ] ]) ifTrue: [
		^ nil ].

	name := record at: 'name' ifAbsent: [ nil ].
	method := record at: 'method' ifAbsent: [ record at: #method ifAbsent: [ nil ] ].
	(method notNil and: [ method isCompiledMethod ]) ifFalse: [ method := nil ].
	(method isNil and: [ name isString ]) ifTrue: [
		method := self resolveMethodFromName: name ].
	method ifNil: [
		aliases := record at: 'aliases' ifAbsent: [ #(  ) ].
		aliases do: [ :al |
			method ifNil: [
				al isString ifTrue: [ method := self resolveMethodFromName: al ] ] ] ].
	method ifNil: [
		| label |
		label := name ifNil: [ record at: 'id' ifAbsent: [ '<unnamed>' ] ].
		skipMissing
			ifTrue: [
				skipped add: label -> 'Method not found in live image'.
				^ nil ]
			ifFalse: [
				self error: 'Profile method not found in live image: ' , label printString ] ].

	overrides := self extractOverridesFromRecord: record.
	spec := Dictionary new
		        at: #method put: method;
		        at: #displayName put: ((name isString and: [ name isNotEmpty ])
				         ifTrue: [ name ]
				         ifFalse: [ LLVMAOTProfileExporter methodDisplayNameFor: method ]);
		        at: #overrides put: overrides;
		        yourself.
	(record at: 'id' ifAbsent: [ nil ]) ifNotNil: [ :mid |
		spec at: #id put: mid ].
	^ spec
]

{ #category : 'private - resolution' }
LLVMAOTProfileCompiler >> resolveEntrySpecFromItem: item filterByTarget: filterByTarget skipMissing: skipMissing [

	^ self
		  resolveEntrySpecFromItem: item
		  filterByTarget: filterByTarget
		  skipMissing: skipMissing
		  batch: nil
]

{ #category : 'private - resolution' }
LLVMAOTProfileCompiler >> resolveEntrySpecFromItem: item filterByTarget: filterByTarget skipMissing: skipMissing batch: batchOrNil [

	(batchOrNil notNil and: [
		 (batchOrNil at: #strictProfileMode) == true and: [ item isDictionary not ] ]) ifTrue: [
		self error: 'Profile method entry must be a Dictionary' ].

	(item isKindOf: LLVMAOTMethodSpec) ifTrue: [
		(filterByTarget and: [
			 item aotTarget ~= 'all' and: [ item aotTarget ~= self activeTargetString ] ]) ifTrue: [
			^ nil ].
		^ Dictionary new
			  at: #method put: item;
			  at: #displayName put: item name;
			  at: #id put: item id;
			  at: #overrides put: (self extractOverridesFromMethodSpec: item);
			  yourself ].

	item isCompiledMethod ifTrue: [
		filterByTarget ifTrue: [
			| pragmaTarget |
			pragmaTarget := LLVMAOTPragmaPlugin
				                aotTargetForMethod: item
				                ifInvalid: [ :msg | nil ].
			(pragmaTarget notNil and: [
				 pragmaTarget ~~ #all and: [ pragmaTarget asString ~= self activeTargetString ] ])
				ifTrue: [ ^ nil ] ].
		^ Dictionary new
			  at: #method put: item;
			  at: #displayName put: (LLVMAOTProfileExporter methodDisplayNameFor: item);
			  at: #overrides put: Dictionary new;
			  yourself ].

	item isDictionary ifTrue: [
		^ self
			  resolveEntrySpecFromDictionary: item
			  filterByTarget: filterByTarget
			  skipMissing: skipMissing
			  batch: batchOrNil ].

	item isAssociation ifTrue: [
		^ self resolveEntrySpecFromAssociation: item skipMissing: skipMissing ].

	(item isArray and: [ item isString not ]) ifTrue: [
		^ self resolveEntrySpecFromArray: item skipMissing: skipMissing ].

	item isString ifTrue: [
		| m |
		m := self resolveMethodFromName: item.
		m ifNil: [
			skipMissing
				ifTrue: [
					skipped add: item -> 'Method name not found in live image'.
					^ nil ]
				ifFalse: [ self error: 'Method not found in live image: ' , item ] ].
		^ Dictionary new
			  at: #method put: m;
			  at: #displayName put: item;
			  at: #overrides put: Dictionary new;
			  yourself ].

	self error: 'Unsupported method spec item: ' , item printString
]

{ #category : 'private - resolution' }
LLVMAOTProfileCompiler >> resolveMethodFromName: aMethodNameString [
	"Parse `'ClassName>>#selector'` or `'ClassName class>>#selector'` and resolve the live `CompiledMethod`, or nil."

	| idx clsPart selPart isClassSide clsName cls selSym |
	(aMethodNameString isString and: [ aMethodNameString isNotEmpty ]) ifFalse: [ ^ nil ].
	idx := aMethodNameString findString: '>>#'.
	idx > 0 ifFalse: [ ^ nil ].
	clsPart := (aMethodNameString copyFrom: 1 to: idx - 1) trimBoth.
	selPart := aMethodNameString copyFrom: idx + 3 to: aMethodNameString size.
	(clsPart isEmpty or: [ selPart isEmpty ]) ifTrue: [ ^ nil ].
	(clsPart endsWith: ' class')
		ifTrue: [
			isClassSide := true.
			clsName := (clsPart copyFrom: 1 to: clsPart size - 6) trimBoth ]
		ifFalse: [
			(clsPart endsWith: ' classTrait')
				ifTrue: [
					isClassSide := true.
					clsName := (clsPart copyFrom: 1 to: clsPart size - 11) trimBoth ]
				ifFalse: [
					isClassSide := false.
					clsName := clsPart ] ].
	cls := Smalltalk globals at: clsName asSymbol ifAbsent: [ nil ].
	cls ifNil: [ ^ nil ].
	isClassSide ifTrue: [ cls := cls classSide ].
	selSym := Symbol findInterned: selPart.
	selSym ifNil: [ ^ nil ].
	^ cls compiledMethodAt: selSym ifAbsent: [ nil ]
]

{ #category : 'private - helpers' }
LLVMAOTProfileCompiler >> resolveTargetTripleAndDataLayoutFor: layout [

	| triple dataLayout canPath |
	triple := self effectiveTargetTripleFor: layout.
	dataLayout := self effectiveDataLayoutFor: layout triple: triple.
	canPath := self optionAt: #canonicalPath ifAbsent: [ nil ].
	canPath ifNotNil: [
		| ref canDl canTr |
		ref := canPath asFileReference.
		ref exists ifTrue: [
			canDl := nil.
			canTr := nil.
			ref readStreamDo: [ :rs |
				| stop |
				stop := false.
				[ stop not and: [ rs atEnd not ] ] whileTrue: [
					| ln |
					ln := rs nextLine.
					(ln beginsWith: 'define ')
						ifTrue: [ stop := true ]
						ifFalse: [
							(self extractQuotedStringAfter: 'target datalayout = "' inLine: ln) ifNotNil: [ :v |
								canDl := v ].
							(self extractQuotedStringAfter: 'target triple = "' inLine: ln) ifNotNil: [ :v |
								canTr := v ] ] ] ].
			(canDl notNil and: [ canTr notNil ]) ifTrue: [
				(self triple: canTr matchesLayout: layout defaultTriple: triple) ifTrue: [
					triple := canTr.
					dataLayout := canDl ] ] ] ].
	^ { triple. dataLayout }
]

{ #category : 'private - lowering' }
LLVMAOTProfileCompiler >> seedHeaderDeclsIntoBatch: batch [

	| layout useJit preserveMost nw aotColdCC ccString globalDecls seenGlobals fnDecls seenDecls |
	layout := batch at: #layout.
	useJit := batch at: #useJit.
	preserveMost := (batch at: #preserveMostColdHelpers ifAbsent: [ false ]) == true.
	nw := layout isWasm
		      ifTrue: [ '' ]
		      ifFalse: [ ' nounwind' ].
	aotColdCC := preserveMost
		             ifTrue: [ 'preserve_mostcc ' ]
		             ifFalse: [ '' ].
	ccString := batch at: #cc.
	globalDecls := batch at: #globalDecls.
	seenGlobals := batch at: #seenGlobals.
	fnDecls := batch at: #fnDecls.
	seenDecls := batch at: #seenDecls.

	preserveMost ifTrue: [
		self
			registerUniqueLine: '@llvmir_aot_abi_preserve_most_v1 = external constant i32'
			into: globalDecls
			seen: seenGlobals.
		self
			registerUniqueLine:
				'@llvmir_aot_abi_preserve_most_ref = internal constant ptr @llvmir_aot_abi_preserve_most_v1'
			into: globalDecls
			seen: seenGlobals.
		self
			registerUniqueLine:
				'@llvm.used = appending global [1 x ptr] [ptr @llvmir_aot_abi_preserve_most_ref], section "llvm.metadata"'
			into: globalDecls
			seen: seenGlobals ].

	layout isWasm ifTrue: [
		self
			registerUniqueLine: '@ioHeartbeatPollCountdown = external global i32, align 4'
			into: globalDecls
			seen: seenGlobals ].

	useJit ifTrue: [
		self
			registerUniqueLine:
				'declare ' , ccString
				, ' i64 @llvmir_aot_exec_e0(ptr, ptr, ptr, ptr, i64, i64) nounwind'
			into: fnDecls
			seen: seenDecls.
		self
			registerUniqueLine:
				'declare ' , aotColdCC
				, 'i32 @llvmir_rt_aot_tierup_jit(ptr, ptr, ptr, ptr, i64, ptr, i32) cold noinline' , nw
			into: fnDecls
			seen: seenDecls.
		self
			registerUniqueLine: '@llvmir_aot_chunks = external global [256 x ptr], align 8'
			into: globalDecls
			seen: seenGlobals ].

	{
		('declare void @llvmir_rt_generic(ptr, ptr, ptr, ptr, i64) cold noinline' , nw).
		('declare void @llvmir_rt_exec_method(ptr, ptr, ptr, ptr, i64, ptr, i32) cold noinline' , nw).
		('declare void @llvmir_rt_overflow(ptr, ptr, ptr, ptr, i64) cold noinline' , nw).
		('declare void @llvmir_rt_return(ptr, ptr, ptr, ptr, i64, i64, i32) cold noinline' , nw).
		('declare i32 @llvmir_rt_arith_mixed(ptr, ptr, ptr, ptr, i64) cold noinline' , nw).
		('declare void @llvmir_rt_float_box(ptr, ptr, ptr, ptr, i64, double) cold noinline' , nw).
		('declare void @llvmir_rt_marry_this_context(ptr, ptr, ptr, ptr, i64) cold noinline' , nw).
		('declare void @llvmir_rt_marry_for_closure(ptr, ptr, ptr, ptr, i64, i32) cold noinline' , nw).
		('declare void @llvmir_rt_context_ivar(ptr, ptr, ptr, ptr, i64, i32) cold noinline' , nw).
		('declare ' , aotColdCC , 'i32 @llvmir_rt_aot_events(ptr, ptr, ptr, ptr, i64, i32) cold noinline' , nw).
		('declare ' , aotColdCC , 'i32 @llvmir_rt_aot_prim(ptr, ptr, ptr, ptr, i64, ptr, i32) cold noinline' , nw).
		('declare ' , aotColdCC , 'i32 @llvmir_rt_aot_send_miss(ptr, ptr, ptr, ptr, i64, i64, i32, i32, i32) cold noinline' , nw).
		('declare ' , aotColdCC , 'i32 @llvmir_aot_try_adopt_word_ci(ptr captures(none), i32) cold noinline' , nw).
		('declare ' , aotColdCC , 'i32 @llvmir_aot_is_bitxor_sel(ptr captures(none), i64) cold noinline' , nw , ' memory(readwrite, argmem: none)').
		('declare ' , aotColdCC , 'i32 @llvmir_aot_verify_ksel(ptr captures(none), i64, i32) cold noinline' , nw).
		'declare { i64, i1 } @llvm.sadd.with.overflow.i64(i64, i64)'.
		'declare { i64, i1 } @llvm.ssub.with.overflow.i64(i64, i64)'.
		'declare { i64, i1 } @llvm.smul.with.overflow.i64(i64, i64)'.
		'declare double @llvm.sqrt.f64(double)'.
		'declare i64 @llvm.umax.i64(i64, i64)' } do: [ :declLine |
		self registerUniqueLine: declLine into: fnDecls seen: seenDecls ].

	self
		registerUniqueLine: '@llvmir_aot_ksel = external global [16 x i64], align 8'
		into: globalDecls
		seen: seenGlobals
]

{ #category : 'private - lowering' }
LLVMAOTProfileCompiler >> seedSharedPass3HelpersIntoBatch: batch [
	"Seed mandatory Pass-3 shared runtime helpers when their emitter hooks are loaded."

	| layout mod arithCls closureCls |
	layout := batch at: #layout.
	mod := LLVMModule named: 'llvmir_pass3_shared_helpers'.
	mod targetTriple: (batch at: #triple).
	mod targetDataLayout: (batch at: #dataLayout).
	mod preserveMostColdHelpers: ((batch at: #preserveMostColdHelpers ifAbsent: [ false ]) == true).
	arithCls := Smalltalk globals at: #LLVMAOTArithmeticAndSendEmitter ifAbsent: [ nil ].
	(arithCls notNil and: [ arithCls respondsTo: #ensureSharedPass3HelpersOn:layout: ]) ifTrue: [
		arithCls ensureSharedPass3HelpersOn: mod layout: layout ].
	closureCls := Smalltalk globals at: #LLVMAOTSharedClosureHelpers ifAbsent: [ nil ].
	(closureCls notNil and: [ closureCls respondsTo: #emitSharedHelpersOn:layout: ]) ifTrue: [
		closureCls emitSharedHelpersOn: mod layout: layout ].
	mod functions isEmpty ifFalse: [
		self
			collectFromModule: mod
			expectedFnName: ''
			intoBatch: batch ]
]

{ #category : 'private - metadata' }
LLVMAOTProfileCompiler >> splitLinesLF: aString [

	| lines n start |
	lines := OrderedCollection new.
	n := aString size.
	start := 1.
	[ start <= n ] whileTrue: [
		| nl |
		nl := aString indexOf: Character lf startingAt: start.
		nl = 0
			ifTrue: [
				lines add: (aString copyFrom: start to: n).
				start := n + 1 ]
			ifFalse: [
				lines add: (aString copyFrom: start to: nl - 1).
				start := nl + 1 ] ].
	^ lines
]

{ #category : 'private - helpers' }
LLVMAOTProfileCompiler >> stripNoUnwindFromAttributes: anAttrString [

	| kept |
	anAttrString ifNil: [ ^ '' ].
	kept := anAttrString substrings reject: [ :tok | tok = 'nounwind' ].
	^ ' ' join: kept
]

{ #category : 'private - helpers' }
LLVMAOTProfileCompiler >> stripNoUnwindFromDeclLine: aDeclLine [

	| atIdx lp rp depth i n attrs |
	atIdx := aDeclLine indexOf: $@.
	lp := atIdx > 0
		      ifTrue: [ aDeclLine indexOf: $( startingAt: atIdx + 1 ]
		      ifFalse: [ aDeclLine indexOf: $( ].
	lp > 0 ifFalse: [ ^ aDeclLine ].
	rp := 0.
	depth := 1.
	n := aDeclLine size.
	i := lp + 1.
	[ i <= n and: [ rp = 0 ] ] whileTrue: [
		| ch |
		ch := aDeclLine at: i.
		ch == $( ifTrue: [ depth := depth + 1 ].
		ch == $) ifTrue: [
			depth := depth - 1.
			depth = 0 ifTrue: [ rp := i ] ].
		i := i + 1 ].
	(rp > 0 and: [ rp < n ]) ifFalse: [ ^ aDeclLine ].
	attrs := self stripNoUnwindFromAttributes: (aDeclLine copyFrom: rp + 1 to: n).
	^ attrs isEmpty
		  ifTrue: [ aDeclLine copyFrom: 1 to: rp ]
		  ifFalse: [ (aDeclLine copyFrom: 1 to: rp) , ' ' , attrs ]
]

{ #category : 'private - helpers' }
LLVMAOTProfileCompiler >> triple: canonicalTripleString matchesLayout: layout defaultTriple: defaultTripleString [

	| trLow layoutTrLow archOk osOk |
	trLow := canonicalTripleString asString asLowercase.
	layout isWasm ifTrue: [ ^ trLow includesSubstring: 'wasm64' ].
	layoutTrLow := defaultTripleString asString asLowercase.
	archOk := ((layoutTrLow includesSubstring: 'x86_64') and: [ trLow includesSubstring: 'x86_64' ])
		          or: [
			          ((layoutTrLow includesSubstring: 'aarch64') or: [
				           layoutTrLow includesSubstring: 'arm64' ]) and: [
				          (trLow includesSubstring: 'aarch64') or: [
					          trLow includesSubstring: 'arm64' ] ] ].
	osOk := ((layoutTrLow includesSubstring: 'linux') and: [ trLow includesSubstring: 'linux' ])
		        or: [
			        ((layoutTrLow includesSubstring: 'apple') or: [
				         (layoutTrLow includesSubstring: 'darwin') or: [
					         layoutTrLow includesSubstring: 'macos' ] ]) and: [
				        (trLow includesSubstring: 'apple') or: [
					        (trLow includesSubstring: 'darwin') or: [
						        trLow includesSubstring: 'macos' ] ] ] ].
	^ archOk and: [ osOk ]
]

{ #category : 'private - helpers' }
LLVMAOTProfileCompiler >> signedI64String: anInteger [

	| u64 s64 |
	u64 := anInteger bitAnd: 16rFFFFFFFFFFFFFFFF.
	s64 := u64 >= 16r8000000000000000
		       ifTrue: [ u64 - 16r10000000000000000 ]
		       ifFalse: [ u64 ].
	^ s64 asString
]

{ #category : 'accessing' }
LLVMAOTProfileCompiler >> skipped [

	^ skipped ifNil: [ #(  ) ]
]

{ #category : 'accessing' }
LLVMAOTProfileCompiler >> targetLayout [

	^ targetLayout
]

{ #category : 'accessing' }
LLVMAOTProfileCompiler >> targetLayout: anLLVMTargetLayoutOrNil [

	targetLayout := anLLVMTargetLayoutOrNil
]

{ #category : 'private - helpers' }
LLVMAOTProfileCompiler >> validatedMaxEntries [

	| raw |
	raw := self optionAt: #maxEntries ifAbsent: [ self class maxEntries ].
	((raw isKindOf: Boolean) not and: [
		 raw isInteger and: [ raw >= 0 and: [ raw <= self class maxEntries ] ] ]) ifFalse: [
		self error:
			'Invalid maxEntries: ' , raw printString , ' (expected integer 0..'
			, self class maxEntries asString , ')' ].
	^ raw min: self class maxEntries
]

{ #category : 'private - helpers' }
LLVMAOTProfileCompiler >> validatedPinPolicy [

	| raw sym |
	raw := self optionAt: #pinPolicy ifAbsent: [ #auto ].
	sym := raw asString asLowercase asSymbol.
	(#( #auto #m6 #none ) includes: sym) ifFalse: [
		self error: 'Invalid pinPolicy: ' , raw printString , ' (expected #auto, #m6, or #none)' ].
	^ sym
]

{ #category : 'private - lowering' }
LLVMAOTProfileCompiler >> writeAotTableWithBloomWords: bloomWords maxBcLen: maxBcLen useJit: useJit on: s [

	| count |
	count := compiledEntries size.
	count = 0
		ifTrue: [
			s
				nextPutAll: '@llvmir_aot_table = dso_local constant [0 x %struct.LLVMIRAotEntry] zeroinitializer, align 8';
				lf ]
		ifFalse: [
			s
				nextPutAll: '@llvmir_aot_table = dso_local constant [';
				print: count;
				nextPutAll: ' x %struct.LLVMIRAotEntry] [';
				lf.
			compiledEntries withIndexDo: [ :rec :idx |
				| sep |
				sep := idx < count
					       ifTrue: [ ',' ]
					       ifFalse: [ '' ].
				self
					appendEntry: rec
					toModuleStream: s
					separator: sep
					useJit: useJit ].
			s nextPutAll: '], align 8'; lf ].

	s
		nextPutAll: '@llvmir_aot_table_count = dso_local constant i32 ';
		print: count;
		nextPutAll: ', align 4'; lf;
		nextPutAll: '@llvmir_aot_bloom = dso_local constant [16 x i64] [ '.
	bloomWords withIndexDo: [ :w :idx |
		idx > 1 ifTrue: [ s nextPutAll: ', ' ].
		s
			nextPutAll: 'i64 ';
			nextPutAll: (self signedI64String: w) ].
	s
		nextPutAll: ' ], align 8'; lf;
		nextPutAll: '@llvmir_aot_max_bclen = dso_local constant i32 ';
		print: maxBcLen;
		nextPutAll: ', align 4'; lf
]

{ #category : 'private - lowering' }
LLVMAOTProfileCompiler >> writeBytecodeConstantForEntry: rec on: s [

	| mid bc |
	mid := rec at: #id.
	bc := rec at: #bytecodes.
	s
		nextPutAll: '@llvmir_aot_bc_';
		nextPutAll: mid;
		nextPutAll: ' = private unnamed_addr constant [';
		print: bc size;
		nextPutAll: ' x i8] [ '.
	bc withIndexDo: [ :b :idx |
		idx > 1 ifTrue: [ s nextPutAll: ', ' ].
		s
			nextPutAll: 'i8 ';
			print: b ].
	s nextPutAll: ' ], align 1'; lf
]

{ #category : 'private - lowering' }
LLVMAOTProfileCompiler >> writeModuleHeaderFromBatch: batch on: s [

	| layout triple dataLayout srcFile |
	layout := batch at: #layout.
	triple := batch at: #triple.
	dataLayout := batch at: #dataLayout.
	srcFile := self optionAt: #sourceFilename ifAbsent: [ 'llvmir_pass3_aot.ll' ].

	s nextPutAll: '; Generated by LLVMAOTProfileCompiler'; lf.
	s nextPutAll: '; Pass 3: Offline Whole-Method AOT ('.
	s nextPutAll: (LLVMIRPrinter formatCommentText: triple).
	s nextPutAll: ', address32='; print: layout address32.
	s nextPutAll: ', with_jit='; print: (batch at: #useJit).
	s nextPutAll: ', methods='; print: compiledEntries size; nextPut: $); lf.
	s nextPutAll: 'source_filename = "'; nextPutAll: (LLVMIRPrinter escapeIRString: srcFile); nextPut: $"; lf.
	s nextPutAll: 'target datalayout = "'; nextPutAll: (LLVMIRPrinter escapeIRString: dataLayout); nextPut: $"; lf.
	s nextPutAll: 'target triple = "'; nextPutAll: (LLVMIRPrinter escapeIRString: triple); nextPut: $"; lf; lf.
	s nextPutAll: '%struct.LLVMIRAotEntry = type { i64, i64, i32, i32, ptr, ptr, ptr }'; lf; lf
]

{ #category : 'private - lowering' }
LLVMAOTProfileCompiler >> writeModuleMetadataNodes: mdNodes debugInfo: debugInfoBoolean on: s [

	(mdNodes isEmpty and: [ debugInfoBoolean not ]) ifTrue: [ ^ self ].
	s lf.
	debugInfoBoolean ifTrue: [
		s
			nextPutAll: '!llvm.dbg.cu = !{!3}'; lf;
			nextPutAll: '!llvm.module.flags = !{!6, !7}'; lf ].
	mdNodes withIndexDo: [ :content :idx |
		s
			nextPut: $!;
			print: idx - 1;
			nextPutAll: ' = ';
			nextPutAll: content;
			lf ]
]

{ #category : 'private - lowering' }
LLVMAOTProfileCompiler >> writeModuleMetadataNodes: mdNodes on: s [

	^ self writeModuleMetadataNodes: mdNodes debugInfo: false on: s
]

{ #category : 'private - lowering' }
LLVMAOTProfileCompiler >> writeModuleSectionsFromBatch: batch on: s [

	(batch at: #globalDecls) do: [ :gLine | s nextPutAll: gLine; lf ].
	(batch at: #fnDecls) do: [ :dLine | s nextPutAll: dLine; lf ].
	s lf.

	compiledEntries isNotEmpty ifTrue: [
		compiledEntries do: [ :rec |
			self writeBytecodeConstantForEntry: rec on: s ].
		s lf ].

	(batch at: #sharedHelperStrings) do: [ :fnText |
		s nextPutAll: fnText; lf ].

	(batch at: #methodFunctionStrings) do: [ :fnText |
		s nextPutAll: fnText; lf ]
]
