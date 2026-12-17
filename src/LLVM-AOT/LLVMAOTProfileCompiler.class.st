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
		'compiledEntries',
		'skipped',
		'irString'
	],
	#category : 'LLVM-AOT',
	#package : 'LLVM-AOT'
}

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
	self writeModuleMetadataNodes: (batch at: #mergedMetadataNodes) on: s.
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

	| idMap emittedFnNames sharedHelpers methodFunctions |
	mod globals do: [ :gLine |
		self
			registerUniqueLine: gLine
			into: (batch at: #globalDecls)
			seen: (batch at: #seenGlobals) ].
	mod declarations do: [ :dLine |
		self
			registerUniqueLine: dLine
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
				rendered := self printFunction: fn remappingMetadataWith: idMap.
				methodFunctions add: rendered ]
			ifFalse: [
				(emittedFnNames includes: fnName) ifFalse: [
					emittedFnNames add: fnName.
					rendered := self printFunction: fn remappingMetadataWith: idMap.
					sharedHelpers add: rendered ] ] ]
]

{ #category : 'compiling' }
LLVMAOTProfileCompiler >> compileItems: aCollection defaultFilterByTarget: defaultFilterBool [

	| batch filterByTarget skipMissing |
	batch := self newBatchState.
	filterByTarget := (self optionAt: #filterByTarget ifAbsent: [ defaultFilterBool ]) == true.
	skipMissing := (self optionAt: #skipMissing ifAbsent: [ false ]) == true.

	compiledEntries := OrderedCollection new.
	skipped := OrderedCollection new.

	self seedHeaderDeclsIntoBatch: batch.

	aCollection do: [ :item |
		| spec |
		spec := self
			        resolveEntrySpecFromItem: item
			        filterByTarget: filterByTarget
			        skipMissing: skipMissing.
		spec ifNotNil: [
			self lowerAndAppendSpec: spec intoBatch: batch ] ].

	irString := self assembleModuleIRFromBatch: batch.
	^ irString
]

{ #category : 'compiling' }
LLVMAOTProfileCompiler >> compileMethods: aCollection [

	^ self compileItems: aCollection defaultFilterByTarget: false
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
		fmt = 1 ifFalse: [
			self error: 'Unsupported AOT profile format_version: ' , fmt printString ] ].
	rawMethods := aProfileDictionary
		              at: 'methods'
		              ifAbsent: [ self error: 'AOT profile dictionary missing "methods" array' ].
	(rawMethods isCollection and: [ rawMethods isSequenceable and: [ rawMethods isString not ] ])
		ifFalse: [ self error: 'AOT profile "methods" field must be an array' ].
	^ self compileItems: rawMethods defaultFilterByTarget: true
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

	^ self compileItems: anExporter entries defaultFilterByTarget: true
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
	^ (artifact flags bitAnd: 7) bitOr: (pinJit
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
			| kMap |
			kMap := Dictionary new.
			ksels do: [ :pair |
				(pair isCollection and: [ pair size >= 2 ]) ifTrue: [
					kMap at: pair first put: pair second ] ].
			overrides at: #knownSendMap put: kMap ] ].
	^ overrides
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

	((batch at: #deduplicate) and: [ method isCompiledMethod ]) ifTrue: [
		dedupKey := (LLVMAOTFrameModel headerOopForMethod: method)
		            -> (bc := self extractBytecodesFromMethod: method).
		((batch at: #seenKeys) includes: dedupKey) ifTrue: [ ^ self ] ].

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

	bc ifNil: [ bc := self extractBytecodesFromMethod: method ].
	dedupKey ifNil: [ dedupKey := artifact headerOop -> bc ].
	(batch at: #seenKeys) add: dedupKey.
	(batch at: #seenIds) add: mid.

	self
		collectFromModule: artifact module
		expectedFnName: artifact functionName
		intoBatch: batch.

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

	| aotEntryIds rawNodes idMap |
	aotEntryIds := Set new.
	aModule namedMetadata do: [ :assoc |
		assoc key = 'llvmir.aot.entries' ifTrue: [
			aotEntryIds addAll: assoc value ] ].
	rawNodes := aModule metadataNodes.
	idMap := Dictionary new.
	0 to: rawNodes size - 1 do: [ :oldId |
		(aotEntryIds includes: oldId) ifFalse: [
			| newId |
			newId := mergedMetadataNodes size.
			idMap at: oldId put: newId.
			mergedMetadataNodes add: nil ] ].
	0 to: rawNodes size - 1 do: [ :oldId |
		(idMap at: oldId ifAbsent: [ nil ]) ifNotNil: [ :newId |
			| rewritten |
			rewritten := self remapMetadataRefsIn: (rawNodes at: oldId + 1) using: idMap.
			mergedMetadataNodes at: newId + 1 put: rewritten ] ].
	^ idMap
]

{ #category : 'private - lowering' }
LLVMAOTProfileCompiler >> newBatchState [

	| layout useJit b |
	layout := self effectiveTargetLayout.
	layout address32 ifTrue: [
		self error: 'address32 = true (i32 address locals) is not yet supported by pure-Smalltalk LLVMAOTProfileCompiler; use address32: false (wasm64)' ].
	useJit := layout hasJit and: [ layout isWasm not ].
	b := Dictionary new.
	b at: #layout put: layout.
	b at: #useJit put: useJit.
	b at: #cc put: layout callingConventionName.
	b at: #deduplicate put: ((self optionAt: #deduplicate ifAbsent: [ true ]) == true).
	b at: #skipUnsupported put: ((self optionAt: #skipUnsupported ifAbsent: [ false ]) == true).
	b at: #maxEntries put: (self optionAt: #maxEntries ifAbsent: [ LLVMAOTProfileExporter maxEntries ]).
	b at: #pinPolicy put: self validatedPinPolicy.
	b at: #forceBailSupport put: ((self optionAt: #forceBailSupport ifAbsent: [ false ]) == true).
	b at: #seenKeys put: Set new.
	b at: #seenIds put: Set new.
	b at: #globalDecls put: OrderedCollection new.
	b at: #seenGlobals put: Set new.
	b at: #fnDecls put: OrderedCollection new.
	b at: #seenDecls put: Set new.
	b at: #sharedHelperStrings put: OrderedCollection new.
	b at: #methodFunctionStrings put: OrderedCollection new.
	b at: #mergedMetadataNodes put: OrderedCollection new.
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

{ #category : 'private - metadata' }
LLVMAOTProfileCompiler >> printFunction: anLLVMFunction remappingMetadataWith: idMap [

	| s |
	s := WriteStream on: (String new: 512).
	s nextPutAll: 'define '.
	(anLLVMFunction linkage notNil and: [ anLLVMFunction linkage isNotEmpty ]) ifTrue: [
		s
			nextPutAll: anLLVMFunction linkage;
			space ].
	s
		nextPutAll: anLLVMFunction returnType irString;
		nextPutAll: ' @';
		nextPutAll: (LLVMIRPrinter formatIdentifier: anLLVMFunction name);
		nextPut: $(.
	anLLVMFunction arguments withIndexDo: [ :arg :i |
		i > 1 ifTrue: [ s nextPutAll: ', ' ].
		s nextPutAll: arg typedOperand ].
	s nextPut: $).
	(anLLVMFunction attributes notNil and: [ anLLVMFunction attributes isNotEmpty ]) ifTrue: [
		s
			space;
			nextPutAll: anLLVMFunction attributes ].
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

	| recTarget name method aliases overrides spec |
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
			  skipMissing: skipMissing ].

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

{ #category : 'private - lowering' }
LLVMAOTProfileCompiler >> seedHeaderDeclsIntoBatch: batch [

	| layout useJit ccString globalDecls seenGlobals fnDecls seenDecls |
	layout := batch at: #layout.
	useJit := batch at: #useJit.
	ccString := batch at: #cc.
	globalDecls := batch at: #globalDecls.
	seenGlobals := batch at: #seenGlobals.
	fnDecls := batch at: #fnDecls.
	seenDecls := batch at: #seenDecls.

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
				'declare i32 @llvmir_rt_aot_tierup_jit(ptr, ptr, ptr, ptr, i64, ptr, i32) cold noinline nounwind'
			into: fnDecls
			seen: seenDecls.
		self
			registerUniqueLine: '@llvmir_aot_chunks = external global [256 x ptr], align 8'
			into: globalDecls
			seen: seenGlobals ].

	#( 'declare void @llvmir_rt_generic(ptr, ptr, ptr, ptr, i64) cold noinline nounwind'
	   'declare void @llvmir_rt_exec_method(ptr, ptr, ptr, ptr, i64, ptr, i32) cold noinline nounwind'
	   'declare void @llvmir_rt_overflow(ptr, ptr, ptr, ptr, i64) cold noinline nounwind'
	   'declare void @llvmir_rt_return(ptr, ptr, ptr, ptr, i64, i64, i32) cold noinline nounwind'
	   'declare i32 @llvmir_rt_arith_mixed(ptr, ptr, ptr, ptr, i64) cold noinline nounwind'
	   'declare void @llvmir_rt_float_box(ptr, ptr, ptr, ptr, i64, double) cold noinline nounwind'
	   'declare void @llvmir_rt_marry_this_context(ptr, ptr, ptr, ptr, i64) cold noinline nounwind'
	   'declare void @llvmir_rt_marry_for_closure(ptr, ptr, ptr, ptr, i64, i32) cold noinline nounwind'
	   'declare void @llvmir_rt_context_ivar(ptr, ptr, ptr, ptr, i64, i32) cold noinline nounwind'
	   'declare i32 @llvmir_rt_aot_events(ptr, ptr, ptr, ptr, i64, i32) cold noinline nounwind'
	   'declare i32 @llvmir_rt_aot_prim(ptr, ptr, ptr, ptr, i64, ptr, i32) cold noinline nounwind'
	   'declare i32 @llvmir_rt_aot_send_miss(ptr, ptr, ptr, ptr, i64, i64, i32, i32, i32) cold noinline nounwind'
	   'declare i32 @llvmir_aot_try_adopt_word_ci(ptr, i32) cold noinline nounwind'
	   'declare i32 @llvmir_aot_is_bitxor_sel(ptr, i64) cold noinline nounwind'
	   'declare i32 @llvmir_aot_verify_ksel(ptr, i64, i32) cold noinline nounwind'
	   'declare { i64, i1 } @llvm.sadd.with.overflow.i64(i64, i64)'
	   'declare { i64, i1 } @llvm.ssub.with.overflow.i64(i64, i64)'
	   'declare { i64, i1 } @llvm.smul.with.overflow.i64(i64, i64)'
	   'declare double @llvm.sqrt.f64(double)' ) do: [ :declLine |
		self registerUniqueLine: declLine into: fnDecls seen: seenDecls ].

	self
		registerUniqueLine: '@llvmir_aot_ksel = external global [16 x i64], align 8'
		into: globalDecls
		seen: seenGlobals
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
	triple := self effectiveTargetTripleFor: layout.
	dataLayout := self effectiveDataLayoutFor: layout triple: triple.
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
LLVMAOTProfileCompiler >> writeModuleMetadataNodes: mdNodes on: s [

	mdNodes isEmpty ifTrue: [ ^ self ].
	s lf.
	mdNodes withIndexDo: [ :content :idx |
		s
			nextPut: $!;
			print: idx - 1;
			nextPutAll: ' = ';
			nextPutAll: content;
			lf ]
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
