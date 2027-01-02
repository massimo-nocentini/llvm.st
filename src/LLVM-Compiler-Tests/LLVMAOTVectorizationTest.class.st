"
I test Milestone M5 Pass 3 AOT numeric array specializations (`#Float32Array`, `#Float64Array`, `#WordArray`) and `<llvmAotVectorize>` strip-mined vectorization kernels across `LLVMAOTPragmaPlugin`, `LLVMAOTProfileExporter`, `LLVMAOTEligibility`, and `LLVMCompiler`.

I also provide a reusable pure-Smalltalk kernel corpus (`corpusKernelSources`) covering all 4 vectorizable Spur64 array types (`Float32Array`, `Float64Array`, `WordArray`, `ByteArray`) with reference equivalence tests across scalar-tail, vector-aligned, multi-chunk (>256 elements), aliased, and mismatched-length (`SubscriptOutOfBounds`) inputs plus IEEE-754, division-by-zero (`ZeroDivide`), out-of-range scalar, and unsigned 32-bit boundary values.

Note on execution mode: running the corpus equivalence tests on a stock VM validates the reference Smalltalk kernels and edge-case semantics; compiling `corpusKernelSources` into a Pass 3 AOT VM (`extract_aot_profile.py` + `lower_pass3_aot.py`) exercises the strip-mined SIMD path against the exact same reference assertions.
"
Class {
	#name : 'LLVMAOTVectorizationTest',
	#superclass : 'TestCase',
	#instVars : [
		'previouslyInstalledPlugins',
		'temporaryGlobalClasses'
	],
	#category : 'LLVM-Compiler-Tests',
	#package : 'LLVM-Compiler-Tests'
}

{ #category : 'constants' }
LLVMAOTVectorizationTest class >> corpusKernelSources [
	"Reusable Milestone M5 <llvmAotVectorize> kernel corpus covering Float32Array, Float64Array, WordArray, and ByteArray"

	^ {
		  (#f32Add:with:into: -> 'f32Add: a with: b into: c
	<llvmAot>
	<llvmAotType: #a as: #Float32Array>
	<llvmAotType: #b as: #Float32Array>
	<llvmAotType: #c as: #Float32Array>
	<llvmAotVectorize>
	1 to: a size do: [ :i | c at: i put: (a at: i) + (b at: i) ].
	^ c').
		  (#f32Scale:by:into: -> 'f32Scale: a by: k into: c
	<llvmAot>
	<llvmAotType: #a as: #Float32Array>
	<llvmAotType: #k as: #SmallFloat64>
	<llvmAotType: #c as: #Float32Array>
	<llvmAotVectorize>
	1 to: a size do: [ :i | c at: i put: (a at: i) * k ].
	^ c').
		  (#f32ScaleInPlace:by: -> 'f32ScaleInPlace: a by: k
	<llvmAot>
	<llvmAotType: #a as: #Float32Array>
	<llvmAotType: #k as: #SmallFloat64>
	<llvmAotVectorize>
	1 to: a size do: [ :i | a at: i put: (a at: i) * k ].
	^ a').
		  (#f64Add:with:into: -> 'f64Add: a with: b into: c
	<llvmAot>
	<llvmAotType: #a as: #Float64Array>
	<llvmAotType: #b as: #Float64Array>
	<llvmAotType: #c as: #Float64Array>
	<llvmAotVectorize>
	1 to: a size do: [ :i | c at: i put: (a at: i) + (b at: i) ].
	^ c').
		  (#f64Axpy:scale:plus:into: -> 'f64Axpy: a scale: k plus: b into: c
	<llvmAot>
	<llvmAotType: #a as: #Float64Array>
	<llvmAotType: #k as: #SmallFloat64>
	<llvmAotType: #b as: #Float64Array>
	<llvmAotType: #c as: #Float64Array>
	<llvmAotVectorize>
	1 to: a size do: [ :i | c at: i put: (a at: i) * k + (b at: i) ].
	^ c').
		  (#f64Div:by:into: -> 'f64Div: a by: k into: c
	<llvmAot>
	<llvmAotType: #a as: #Float64Array>
	<llvmAotType: #k as: #SmallFloat64>
	<llvmAotType: #c as: #Float64Array>
	<llvmAotVectorize>
	1 to: a size do: [ :i | c at: i put: (a at: i) / k ].
	^ c').
		  (#wordXor:with:into: -> 'wordXor: a with: b into: c
	<llvmAot>
	<llvmAotType: #a as: #WordArray>
	<llvmAotType: #b as: #WordArray>
	<llvmAotType: #c as: #WordArray>
	<llvmAotVectorize>
	1 to: a size do: [ :i | c at: i put: ((a at: i) bitXor: (b at: i)) ].
	^ c').
		  (#wordMask:with:into: -> 'wordMask: a with: mask into: c
	<llvmAot>
	<llvmAotType: #a as: #WordArray>
	<llvmAotType: #mask as: #SmallInteger>
	<llvmAotType: #c as: #WordArray>
	<llvmAotVectorize>
	1 to: a size do: [ :i | c at: i put: ((a at: i) bitAnd: mask) ].
	^ c').
		  (#wordCopy:into: -> 'wordCopy: a into: c
	<llvmAot>
	<llvmAotType: #a as: #WordArray>
	<llvmAotType: #c as: #WordArray>
	<llvmAotVectorize>
	1 to: a size do: [ :i | c at: i put: (a at: i) ].
	^ c').
		  (#wordSum: -> 'wordSum: a
	<llvmAot>
	<llvmAotType: #a as: #WordArray>
	<llvmAotVectorize>
	| s |
	s := 0.
	1 to: a size do: [ :i | s := s + (a at: i) ].
	^ s').
		  (#byteXor:with:into: -> 'byteXor: a with: b into: c
	<llvmAot>
	<llvmAotType: #a as: #ByteArray>
	<llvmAotType: #b as: #ByteArray>
	<llvmAotType: #c as: #ByteArray>
	<llvmAotVectorize>
	1 to: a size do: [ :i | c at: i put: ((a at: i) bitXor: (b at: i)) ].
	^ c').
		  (#byteCopy:into: -> 'byteCopy: a into: c
	<llvmAot>
	<llvmAotType: #a as: #ByteArray>
	<llvmAotType: #c as: #ByteArray>
	<llvmAotVectorize>
	1 to: a size do: [ :i | c at: i put: (a at: i) ].
	^ c').
		  (#byteCount:equalTo: -> 'byteCount: a equalTo: target
	<llvmAot>
	<llvmAotType: #a as: #ByteArray>
	<llvmAotType: #target as: #SmallInteger>
	<llvmAotVectorize>
	| cnt |
	cnt := 0.
	1 to: a size do: [ :i | (a at: i) = target ifTrue: [ cnt := cnt + 1 ] ].
	^ cnt').
		  (#byteSum: -> 'byteSum: a
	<llvmAot>
	<llvmAotType: #a as: #ByteArray>
	<llvmAotVectorize>
	| s |
	s := 0.
	1 to: a size do: [ :i | s := s + (a at: i) ].
	^ s') }
]

{ #category : 'constants' }
LLVMAOTVectorizationTest class >> corpusTestLengths [
	"Cover empty, scalar-tail only, 128/256-bit aligned multiples, vector + scalar remainder, and multi-chunk (>256) strip-mine boundaries"

	^ #( 0 1 2 3 4 7 8 15 16 17 31 32 33 65 129 257 1025 )
]

{ #category : 'helpers' }
LLVMAOTVectorizationTest >> assertFloat32Array: actual bitExactEquals: expected [

	self assert: actual size equals: expected size.
	1 to: actual size do: [ :i |
		| aVal eVal |
		aVal := actual at: i.
		eVal := expected at: i.
		eVal isNaN
			ifTrue: [ self assert: aVal isNaN ]
			ifFalse: [
				self assert: (actual basicAt: i) equals: (expected basicAt: i) ] ]
]

{ #category : 'helpers' }
LLVMAOTVectorizationTest >> assertFloat64Array: actual bitExactEquals: expected [

	self assert: actual size equals: expected size.
	1 to: actual size do: [ :i |
		| aVal eVal |
		aVal := actual at: i.
		eVal := expected at: i.
		eVal isNaN
			ifTrue: [ self assert: aVal isNaN ]
			ifFalse: [
				self assert: (actual basicAt: i) equals: (expected basicAt: i) ] ]
]

{ #category : 'helpers' }
LLVMAOTVectorizationTest >> installCorpusIn: aClass [

	^ self class corpusKernelSources collect: [ :assoc |
		  aClass compile: assoc value.
		  aClass >> assoc key ]
]

{ #category : 'helpers' }
LLVMAOTVectorizationTest >> newNamedSubclassOf: aSuperclass named: aSymbol [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old | old removeFromSystem ].
	cls := (aSuperclass << aSymbol package: 'LLVM-Compiler-Tests-Temp') install.
	temporaryGlobalClasses add: cls.
	^ cls
]

{ #category : 'helpers' }
LLVMAOTVectorizationTest >> newNamedTrait: aSymbol [

	| tr |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old | old removeFromSystem ].
	tr := (Trait << aSymbol package: 'LLVM-Compiler-Tests-Temp') install.
	temporaryGlobalClasses add: tr.
	^ tr
]

{ #category : 'running' }
LLVMAOTVectorizationTest >> setUp [

	super setUp.
	previouslyInstalledPlugins := LLVMCompiler plugins select: #isInstalled.
	LLVMCompiler uninstall.
	temporaryGlobalClasses := OrderedCollection new
]

{ #category : 'running' }
LLVMAOTVectorizationTest >> tearDown [

	temporaryGlobalClasses ifNotNil: [
		temporaryGlobalClasses reverseDo: [ :cls |
			(Smalltalk globals at: cls name ifAbsent: [ nil ]) == cls ifTrue: [
				cls removeFromSystem ] ] ].
	temporaryGlobalClasses := nil.
	LLVMCompiler uninstall.
	previouslyInstalledPlugins ifNotNil: [
		previouslyInstalledPlugins do: #install ].
	previouslyInstalledPlugins := nil.
	super tearDown
]

{ #category : 'tests' }
LLVMAOTVectorizationTest >> testByteArrayCorpusEquivalence [
	"Pure-Smalltalk reference equivalence for ByteArray xor, copy, count-equal, and sum across edge lengths, head/tail byte boundaries, aliasing, out-of-range targets, and mismatched lengths"

	| cls obj rng |
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMAOTVecByteFixture.
	self installCorpusIn: cls.
	obj := cls new.
	rng := Random seed: 50504.

	self class corpusTestLengths do: [ :n |
		| a b outXor refXor outCopy refCopy aliasedCopy target refCount refSum |
		a := ByteArray new: n.
		b := ByteArray new: n.
		1 to: n do: [ :i |
			a at: i put: ((rng nextInteger: 256) - 1).
			b at: i put: ((rng nextInteger: 256) - 1) ].
		n >= 4 ifTrue: [
			a at: 1 put: 0; at: 2 put: 127; at: 3 put: 128; at: 4 put: 255.
			b at: 1 put: 255; at: 2 put: 128; at: 3 put: 127; at: 4 put: 0 ].
		"Populate tail boundary values so scalar epilogue lanes are always exercised"
		n >= 1 ifTrue: [ a at: n put: 255. b at: n put: 0 ].
		n >= 2 ifTrue: [ a at: n - 1 put: 128. b at: n - 1 put: 127 ].
		n >= 3 ifTrue: [ a at: n - 2 put: 127. b at: n - 2 put: 128 ].
		n >= 4 ifTrue: [ a at: n - 3 put: 0. b at: n - 3 put: 255 ].

		outXor := ByteArray new: n.
		refXor := ByteArray new: n.
		1 to: n do: [ :i | refXor at: i put: ((a at: i) bitXor: (b at: i)) ].
		self assert: (obj byteXor: a with: b into: outXor) == outXor.
		self assert: outXor equals: refXor.

		outCopy := ByteArray new: n.
		refCopy := a copy.
		self assert: (obj byteCopy: a into: outCopy) == outCopy.
		self assert: outCopy equals: refCopy.

		"Aliased self-copy"
		aliasedCopy := a copy.
		self assert: (obj byteCopy: aliasedCopy into: aliasedCopy) == aliasedCopy.
		self assert: aliasedCopy equals: refCopy.

		#( 0 42 127 128 255 ) do: [ :t |
			target := t.
			refCount := 0.
			1 to: n do: [ :i | (a at: i) = target ifTrue: [ refCount := refCount + 1 ] ].
			self assert: (obj byteCount: a equalTo: target) equals: refCount ].

		refSum := 0.
		1 to: n do: [ :i | refSum := refSum + (a at: i) ].
		self assert: (obj byteSum: a) equals: refSum ].

	"Explicit all-match, zero-match, and out-of-range scalar targets (-1, 256)"
	self assert: (obj byteCount: (ByteArray new: 65 withAll: 16rAA) equalTo: 16rAA) equals: 65.
	self assert: (obj byteCount: (ByteArray new: 65 withAll: 16rAA) equalTo: 16r55) equals: 0.
	self assert: (obj byteSum: (ByteArray new: 65 withAll: 255)) equals: 65 * 255.
	#( 1 17 65 257 ) do: [ :n |
		| sample |
		sample := ByteArray new: n.
		sample at: 1 put: 0; at: n put: 255.
		self assert: (obj byteCount: sample equalTo: -1) equals: 0.
		self assert: (obj byteCount: sample equalTo: 256) equals: 0 ].

	"Mismatched lengths signal SubscriptOutOfBounds"
	self
		should: [ obj byteCopy: (ByteArray new: 17) into: (ByteArray new: 5) ]
		raise: SubscriptOutOfBounds.
	self
		should: [ obj byteCopy: (ByteArray new: 260) into: (ByteArray new: 257) ]
		raise: SubscriptOutOfBounds
]

{ #category : 'tests' }
LLVMAOTVectorizationTest >> testCompileTimeValidationForNumericArrayTypes [
	"Compile-time validation for #Float32Array, #Float64Array, and #WordArray on args, #self (exact & superclasses), incompatible #self, metaclasses, and strict Symbol identity"

	| errClass tr anon cmArgs failedResult |
	errClass := LLVMPragmaPlugin compileErrorClass.
	tr := self newNamedTrait: #LLVMAOTVecValidationTrait.
	anon := Object newAnonymousSubclass.

	self
		assert: LLVMAOTPragmaPlugin validTypeNames
		equals: #( #SmallInteger #SmallFloat64 #Array #ByteArray #ByteString #Float32Array #Float64Array #WordArray ).

	"Direct isType:compatibleWithSelfClass: checks"
	{
		#Float32Array -> Float32Array.
		#Float64Array -> Float64Array.
		#WordArray -> WordArray } do: [ :assoc |
		| sym exactCls |
		sym := assoc key.
		exactCls := assoc value.
		self assert: (LLVMAOTPragmaPlugin isType: sym compatibleWithSelfClass: exactCls).
		self assert: (LLVMAOTPragmaPlugin isType: sym compatibleWithSelfClass: ArrayedCollection).
		self assert: (LLVMAOTPragmaPlugin isType: sym compatibleWithSelfClass: SequenceableCollection).
		self assert: (LLVMAOTPragmaPlugin isType: sym compatibleWithSelfClass: Object).
		self assert: (LLVMAOTPragmaPlugin isType: sym compatibleWithSelfClass: nil).
		self assert: (LLVMAOTPragmaPlugin isType: sym compatibleWithSelfClass: tr).
		self deny: (LLVMAOTPragmaPlugin isType: sym compatibleWithSelfClass: ByteArray).
		self deny: (LLVMAOTPragmaPlugin isType: sym compatibleWithSelfClass: SmallInteger).
		self deny: (LLVMAOTPragmaPlugin isType: sym compatibleWithSelfClass: exactCls class).
		self deny: (LLVMAOTPragmaPlugin isType: sym compatibleWithSelfClass: ArrayedCollection class).
		self deny: (LLVMAOTPragmaPlugin isType: sym compatibleWithSelfClass: anon) ].

	"Cross-array #self incompatibility"
	self deny: (LLVMAOTPragmaPlugin isType: #Float32Array compatibleWithSelfClass: Float64Array).
	self deny: (LLVMAOTPragmaPlugin isType: #Float64Array compatibleWithSelfClass: WordArray).
	self deny: (LLVMAOTPragmaPlugin isType: #WordArray compatibleWithSelfClass: Float32Array).

	"Valid on method arguments (all 3 numeric array types combined with scalars and ByteArray)"
	cmArgs := LLVMAOTPragmaPlugin
		          compile: 'allNumericArrays: a f64: b w: c bytes: d scale: k count: n
	<llvmAot>
	<llvmAotType: #a as: #Float32Array>
	<llvmAotType: #b as: #Float64Array>
	<llvmAotType: #c as: #WordArray>
	<llvmAotType: #d as: #ByteArray>
	<llvmAotType: #k as: #SmallFloat64>
	<llvmAotType: #n as: #SmallInteger>
	<llvmAotVectorize>
	^ n'
		          in: Object.
	self
		assert: (LLVMAOTPragmaPlugin typeHintsForMethod: cmArgs)
		equals: (Dictionary newFrom: {
				 '0' -> 'Float32Array'.
				 '1' -> 'Float64Array'.
				 '2' -> 'WordArray'.
				 '3' -> 'ByteArray'.
				 '4' -> 'SmallFloat64'.
				 '5' -> 'SmallInteger' }).
	self assert: (LLVMAOTPragmaPlugin isVectorizeMethod: cmArgs).

	"Valid on #self for exact class and ArrayedCollection / SequenceableCollection superclasses"
	{
		#Float32Array -> Float32Array.
		#Float64Array -> Float64Array.
		#WordArray -> WordArray } do: [ :assoc |
		| sym exactCls |
		sym := assoc key.
		exactCls := assoc value.
		{ exactCls. ArrayedCollection. SequenceableCollection } do: [ :hostCls |
			| cm |
			cm := LLVMAOTPragmaPlugin
				      compile: 'selfVecKernel
	<llvmAot>
	<llvmAotType: #self as: #' , sym asString , '>
	<llvmAotVectorize>
	^ self size'
				      in: hostCls.
			self
				assert: (LLVMAOTPragmaPlugin typeHintsForMethod: cm)
				equals: (Dictionary newFrom: { 'self' -> sym asString }) ] ].

	"Rejected on incompatible #self classes (ByteArray, SmallInteger, cross-array, metaclasses, anonymous subclass)"
	{
		(#Float32Array -> ByteArray).
		(#Float32Array -> SmallInteger).
		(#Float32Array -> Float64Array).
		(#Float32Array -> Float32Array class).
		(#Float32Array -> anon).
		(#Float64Array -> ByteArray).
		(#Float64Array -> SmallInteger).
		(#Float64Array -> WordArray).
		(#Float64Array -> Float64Array class).
		(#WordArray -> ByteArray).
		(#WordArray -> SmallInteger).
		(#WordArray -> Float32Array).
		(#WordArray -> WordArray class) } do: [ :assoc |
		self
			should: [
				LLVMAOTPragmaPlugin
					compile: 'badSelf
	<llvmAot>
	<llvmAotType: #self as: #' , assoc key asString , '>
	^ self'
					in: assoc value ]
			raise: errClass ].

	"Strict identityIncludes: rejects string literals, wrong-case symbols, and unsupported array names"
	#(
		'''Float32Array'''
		'''Float64Array'''
		'''WordArray'''
		'#float32Array'
		'#float64Array'
		'#wordArray'
		'#FLOAT32ARRAY'
		'#FloatArray'
		'#IntegerArray'
	) do: [ :badTypeSrc |
		self
			should: [
				LLVMAOTPragmaPlugin
					compile: 'badType: a
	<llvmAot>
	<llvmAotType: #a as: ' , badTypeSrc , '>
	^ a'
					in: Object ]
			raise: errClass ].

	"Verify failBlock: diagnostic lists the new valid types"
	failedResult := Object compiler
		                addParsePlugin: LLVMAOTPragmaPlugin;
		                requestor: OCMockRequestor new;
		                failBlock: [ :notice | #failed -> notice ];
		                source: 'badTypeNotice: a
	<llvmAot>
	<llvmAotType: #a as: ''Float32Array''>
	^ a';
		                compile.
	self assert: failedResult key equals: #failed.
	self assert: (failedResult value messageText includesSubstring: '#Float32Array').
	self assert: (failedResult value messageText includesSubstring: '#Float64Array').
	self assert: (failedResult value messageText includesSubstring: '#WordArray')
]

{ #category : 'tests' }
LLVMAOTVectorizationTest >> testCorpusEligibilityAndBatchProfileExport [
	"All 14 M5 corpus kernels are Pass 3 AOT eligible with backward jumps and export cleanly both individually and as a deduplicated batch"

	| cls methods batchExporter json |
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMAOTVecCorpusFixture.
	methods := self installCorpusIn: cls.
	self assert: methods size equals: 14.

	methods do: [ :cm |
		| report hints singleExp entry spec |
		report := LLVMCompiler aotEligibilityFor: cm.
		self assert: report isEligible.
		self assert: report hasBackwardJump.
		hints := LLVMCompiler aotHintsFor: cm.
		self assert: (hints at: #vectorize).
		self assert: (hints at: #types) isNotEmpty.

		singleExp := LLVMAOTProfileExporter forMethods: { cm } target: #all sourceTag: 'm5-corpus'.
		self assert: singleExp entries size equals: 1.
		self assert: singleExp skipped isEmpty.
		entry := singleExp entries first.
		self deny: (entry includesKey: 'aot_vectorize').
		spec := (entry at: 'specializations') first.
		self assert: (spec at: 'vectorize') ].

	"Batch export deduplicates bytecode-identical pairs (f32Add/f64Add, wordXor/byteXor, wordCopy/byteCopy, wordSum/byteSum): 14 -> 10 unique entries"
	batchExporter := LLVMAOTProfileExporter forMethods: methods target: #all sourceTag: 'm5-corpus'.
	self assert: batchExporter skipped isEmpty.
	self assert: batchExporter entries size equals: 10.
	json := batchExporter toJSONString.
	self assert: (json includesSubstring: '"format_version": 1').
	self assert: (json includesSubstring: '"method_count": 10').
	#( 'Float32Array' 'Float64Array' 'WordArray' 'ByteArray' 'SmallFloat64' 'SmallInteger' ) do: [ :typeName |
		self assert: (json includesSubstring: '"' , typeName , '"') ].
	self assert: (json includesSubstring: '"vectorize": true')
]

{ #category : 'tests' }
LLVMAOTVectorizationTest >> testFloat32ArrayCorpusEquivalence [
	"Pure-Smalltalk reference equivalence for Float32Array elementwise add, scale, and in-place scale across edge lengths, head/tail IEEE-754 boundaries, non-f32-exact scale factors, subnormals/overflow, aliasing, and mismatched lengths"

	| cls obj rng edgeA edgeB outEdge refEdge inPlaceEdge |
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMAOTVecF32Fixture.
	self installCorpusIn: cls.
	obj := cls new.
	rng := Random seed: 50501.

	self class corpusTestLengths do: [ :n |
		| a b outAdd refAdd outScale refScale inPlace refInPlace aliasedAdd refAliasedAdd |
		a := Float32Array new: n.
		b := Float32Array new: n.
		1 to: n do: [ :i |
			a at: i put: (rng next * 200.0 - 100.0).
			b at: i put: (rng next * 200.0 - 100.0) ].
		n >= 8 ifTrue: [
			a at: 1 put: 0.0; at: 2 put: -0.0; at: 3 put: 1.0e-40; at: 4 put: Float infinity.
			b at: 1 put: -0.0; at: 2 put: -0.0; at: 3 put: -1.0e-40; at: 4 put: 1.0 ].
		"Populate tail boundary values so scalar epilogue lanes are always exercised"
		n >= 1 ifTrue: [ a at: n put: -0.0. b at: n put: -0.0 ].
		n >= 2 ifTrue: [ a at: n - 1 put: 1.0e-40. b at: n - 1 put: -1.0e-40 ].
		n >= 3 ifTrue: [ a at: n - 2 put: Float infinity. b at: n - 2 put: 1.0 ].
		n >= 4 ifTrue: [ a at: n - 3 put: Float nan. b at: n - 3 put: 2.0 ].

		outAdd := Float32Array new: n.
		refAdd := Float32Array new: n.
		1 to: n do: [ :i | refAdd at: i put: (a at: i) + (b at: i) ].
		self assert: (obj f32Add: a with: b into: outAdd) == outAdd.
		self assertFloat32Array: outAdd bitExactEquals: refAdd.

		"Aliased self-add: f32Add: a with: a into: a"
		aliasedAdd := a copy.
		refAliasedAdd := Float32Array new: n.
		1 to: n do: [ :i | refAliasedAdd at: i put: (a at: i) + (a at: i) ].
		self assert: (obj f32Add: aliasedAdd with: aliasedAdd into: aliasedAdd) == aliasedAdd.
		self assertFloat32Array: aliasedAdd bitExactEquals: refAliasedAdd.

		"Test both f32-exact (-2.75) and non-f32-exact (0.1) scale factors to catch broken float32 pre-rounding"
		#( -2.75 0.1 ) do: [ :k |
			outScale := Float32Array new: n.
			refScale := Float32Array new: n.
			1 to: n do: [ :i | refScale at: i put: (a at: i) * k ].
			self assert: (obj f32Scale: a by: k into: outScale) == outScale.
			self assertFloat32Array: outScale bitExactEquals: refScale.

			inPlace := a copy.
			refInPlace := refScale copy.
			self assert: (obj f32ScaleInPlace: inPlace by: k) == inPlace.
			self assertFloat32Array: inPlace bitExactEquals: refInPlace ] ].

	"IEEE-754 edge values: +0.0, -0.0, +/-Inf, NaN, Float32 subnormals (+/-1.0e-40), and overflow on store (+/-1.0e38 * 10.0 -> +/-Inf)"
	edgeA := Float32Array withAll: { 0.0. -0.0. 1.5. -3.25. Float infinity. Float negativeInfinity. Float nan. 1.0e-40. -1.0e-40. 1.0e38. -1.0e38 }.
	edgeB := Float32Array withAll: { -0.0. -0.0. -1.5. 3.25. 1.0. Float infinity. 2.0. -1.0e-40. 1.0e-40. 1.0e38. -1.0e38 }.
	outEdge := Float32Array new: edgeA size.
	refEdge := Float32Array new: edgeA size.
	1 to: edgeA size do: [ :i | refEdge at: i put: (edgeA at: i) + (edgeB at: i) ].
	obj f32Add: edgeA with: edgeB into: outEdge.
	self assertFloat32Array: outEdge bitExactEquals: refEdge.

	#( -1.0 0.1 10.0 ) do: [ :k |
		refEdge := Float32Array new: edgeA size.
		1 to: edgeA size do: [ :i | refEdge at: i put: (edgeA at: i) * k ].
		obj f32Scale: edgeA by: k into: outEdge.
		self assertFloat32Array: outEdge bitExactEquals: refEdge.

		inPlaceEdge := edgeA copy.
		obj f32ScaleInPlace: inPlaceEdge by: k.
		self assertFloat32Array: inPlaceEdge bitExactEquals: refEdge ].
	self assert: (outEdge at: 10) equals: Float infinity.
	self assert: (outEdge at: 11) equals: Float negativeInfinity.

	"Mismatched lengths signal SubscriptOutOfBounds"
	self
		should: [ obj f32Add: (Float32Array new: 17) with: (Float32Array new: 5) into: (Float32Array new: 17) ]
		raise: SubscriptOutOfBounds.
	self
		should: [ obj f32Add: (Float32Array new: 17) with: (Float32Array new: 17) into: (Float32Array new: 5) ]
		raise: SubscriptOutOfBounds.
	self
		should: [ obj f32Add: (Float32Array new: 260) with: (Float32Array new: 260) into: (Float32Array new: 257) ]
		raise: SubscriptOutOfBounds
]

{ #category : 'tests' }
LLVMAOTVectorizationTest >> testFloat64ArrayCorpusEquivalence [
	"Pure-Smalltalk reference equivalence for Float64Array elementwise add, axpy, and divide-by-scalar across edge lengths, head/tail IEEE-754 boundaries, aliasing, ZeroDivide, and mismatched lengths"

	| cls obj rng edgeA edgeB outEdge refEdge |
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMAOTVecF64Fixture.
	self installCorpusIn: cls.
	obj := cls new.
	rng := Random seed: 50502.

	self class corpusTestLengths do: [ :n |
		| a b outAdd refAdd aliasedAdd refAliasedAdd outAxpy refAxpy outDiv refDiv k divisor |
		a := Float64Array new: n.
		b := Float64Array new: n.
		1 to: n do: [ :i |
			a at: i put: (rng next * 1000.0 - 500.0).
			b at: i put: (rng next * 1000.0 - 500.0) ].
		n >= 8 ifTrue: [
			a at: 1 put: 0.0; at: 2 put: -0.0; at: 3 put: 1.0e-308; at: 4 put: Float infinity.
			b at: 1 put: -0.0; at: 2 put: -0.0; at: 3 put: -1.0e-308; at: 4 put: 1.0 ].
		"Populate tail boundary values so scalar epilogue lanes are always exercised"
		n >= 1 ifTrue: [ a at: n put: -0.0. b at: n put: -0.0 ].
		n >= 2 ifTrue: [ a at: n - 1 put: 1.0e-308. b at: n - 1 put: -1.0e-308 ].
		n >= 3 ifTrue: [ a at: n - 2 put: Float infinity. b at: n - 2 put: 1.0 ].
		n >= 4 ifTrue: [ a at: n - 3 put: Float nan. b at: n - 3 put: 2.0 ].
		k := 1.375.
		divisor := -2.5.

		outAdd := Float64Array new: n.
		refAdd := Float64Array new: n.
		1 to: n do: [ :i | refAdd at: i put: (a at: i) + (b at: i) ].
		self assert: (obj f64Add: a with: b into: outAdd) == outAdd.
		self assertFloat64Array: outAdd bitExactEquals: refAdd.

		"Aliased self-add: f64Add: a with: a into: a"
		aliasedAdd := a copy.
		refAliasedAdd := Float64Array new: n.
		1 to: n do: [ :i | refAliasedAdd at: i put: (a at: i) + (a at: i) ].
		self assert: (obj f64Add: aliasedAdd with: aliasedAdd into: aliasedAdd) == aliasedAdd.
		self assertFloat64Array: aliasedAdd bitExactEquals: refAliasedAdd.

		outAxpy := Float64Array new: n.
		refAxpy := Float64Array new: n.
		1 to: n do: [ :i | refAxpy at: i put: (a at: i) * k + (b at: i) ].
		self assert: (obj f64Axpy: a scale: k plus: b into: outAxpy) == outAxpy.
		self assertFloat64Array: outAxpy bitExactEquals: refAxpy.

		outDiv := Float64Array new: n.
		refDiv := Float64Array new: n.
		1 to: n do: [ :i | refDiv at: i put: (a at: i) / divisor ].
		self assert: (obj f64Div: a by: divisor into: outDiv) == outDiv.
		self assertFloat64Array: outDiv bitExactEquals: refDiv ].

	"IEEE-754 edge values: +0.0, -0.0, +/-Inf, NaN, exact sign of zero on divide"
	edgeA := Float64Array withAll: { 0.0. -0.0. 3.5. -7.25. Float infinity. Float negativeInfinity. Float nan. 1.0e-150 }.
	edgeB := Float64Array withAll: { -0.0. -0.0. -3.5. 7.25. 1.0. Float infinity. 2.0. -1.0e-150 }.
	outEdge := Float64Array new: edgeA size.
	refEdge := Float64Array new: edgeA size.
	1 to: edgeA size do: [ :i | refEdge at: i put: (edgeA at: i) * -2.0 + (edgeB at: i) ].
	obj f64Axpy: edgeA scale: -2.0 plus: edgeB into: outEdge.
	self assertFloat64Array: outEdge bitExactEquals: refEdge.

	refEdge := Float64Array new: edgeA size.
	1 to: edgeA size do: [ :i | refEdge at: i put: (edgeA at: i) / -2.0 ].
	obj f64Div: edgeA by: -2.0 into: outEdge.
	self assertFloat64Array: outEdge bitExactEquals: refEdge.

	"Division by +0.0 and -0.0 signals ZeroDivide on non-empty arrays"
	#( 1 17 257 ) do: [ :n |
		| nonEmpty out |
		nonEmpty := Float64Array new: n withAll: 1.5.
		out := Float64Array new: n.
		self should: [ obj f64Div: nonEmpty by: 0.0 into: out ] raise: ZeroDivide.
		self should: [ obj f64Div: nonEmpty by: -0.0 into: out ] raise: ZeroDivide ].

	"Mismatched lengths signal SubscriptOutOfBounds"
	self
		should: [ obj f64Add: (Float64Array new: 17) with: (Float64Array new: 5) into: (Float64Array new: 17) ]
		raise: SubscriptOutOfBounds.
	self
		should: [ obj f64Add: (Float64Array new: 17) with: (Float64Array new: 17) into: (Float64Array new: 5) ]
		raise: SubscriptOutOfBounds.
	self
		should: [ obj f64Add: (Float64Array new: 260) with: (Float64Array new: 260) into: (Float64Array new: 257) ]
		raise: SubscriptOutOfBounds
]

{ #category : 'tests' }
LLVMAOTVectorizationTest >> testJSONExportAcrossAllFourVectorizableArrayTypes [
	"Verify exact JSON export with self-first canonical numeric arg ordering, vectorize: true, and deduplication across all 4 vectorizable array types"

	| cmSelfF32 cmSelfF64 cmSelfWord cmSelfByte expSelf jsonSelf selfIdx arg0Idx arg1Idx twin1 twin2 twin3 twin4 twinVecDup expDedup entry specs jsonDedup |
	"1. Self-specialized kernels with canonical 'self', '0', '1' ordering for all 4 array types"
	cmSelfF32 := LLVMAOTPragmaPlugin
		             compile: 'scaleInto: out by: k
	<llvmAot>
	<llvmAotType: #k as: #SmallFloat64>
	<llvmAotType: #out as: #Float32Array>
	<llvmAotType: #self as: #Float32Array>
	<llvmAotVectorize>
	1 to: self size do: [ :i | out at: i put: (self at: i) * k ].
	^ out'
		             in: ArrayedCollection.
	cmSelfF64 := LLVMAOTPragmaPlugin
		             compile: 'addInto: out with: other
	<llvmAot>
	<llvmAotType: #other as: #Float64Array>
	<llvmAotType: #out as: #Float64Array>
	<llvmAotType: #self as: #Float64Array>
	<llvmAotVectorize>
	1 to: self size do: [ :i | out at: i put: (self at: i) + (other at: i) ].
	^ out'
		             in: ArrayedCollection.
	cmSelfWord := LLVMAOTPragmaPlugin
		              compile: 'maskInto: out with: mask
	<llvmAot>
	<llvmAotType: #mask as: #SmallInteger>
	<llvmAotType: #out as: #WordArray>
	<llvmAotType: #self as: #WordArray>
	<llvmAotVectorize>
	1 to: self size do: [ :i | out at: i put: ((self at: i) bitAnd: mask) ].
	^ out'
		              in: ArrayedCollection.
	cmSelfByte := LLVMAOTPragmaPlugin
		              compile: 'xorInto: out with: other
	<llvmAot>
	<llvmAotType: #other as: #ByteArray>
	<llvmAotType: #out as: #ByteArray>
	<llvmAotType: #self as: #ByteArray>
	<llvmAotVectorize>
	1 to: self size do: [ :i | out at: i put: ((self at: i) bitXor: (other at: i)) ].
	^ out'
		              in: ArrayedCollection.

	expSelf := LLVMAOTProfileExporter
		           forMethods: { cmSelfF32. cmSelfF64. cmSelfWord. cmSelfByte }
		           target: #all
		           sourceTag: 'vec-self'.
	self assert: expSelf entries size equals: 4.
	self assert: expSelf skipped isEmpty.
	jsonSelf := expSelf toJSONString.
	self assert: (jsonSelf includesSubstring: '"format_version": 1').
	self assert: (jsonSelf includesSubstring: '"method_count": 4').
	self deny: (jsonSelf includesSubstring: '"aot_vectorize"').
	self assert: (jsonSelf includesSubstring: '"vectorize": true').

	"Verify canonical 'self' -> '0' -> '1' ordering inside the Float32Array specialization"
	selfIdx := jsonSelf findString: '"self": "Float32Array"'.
	self assert: selfIdx > 0.
	arg0Idx := jsonSelf findString: '"0": "Float32Array"' startingAt: selfIdx + 1.
	self assert: arg0Idx > selfIdx.
	arg1Idx := jsonSelf findString: '"1": "SmallFloat64"' startingAt: arg0Idx + 1.
	self assert: arg1Idx > arg0Idx.

	"Verify all 4 self array type strings appear"
	#( '"self": "Float32Array"' '"self": "Float64Array"' '"self": "WordArray"' '"self": "ByteArray"' ) do: [ :needle |
		self assert: (jsonSelf includesSubstring: needle) ].

	"2. Bytecode-identical copy twins across all 4 vectorizable array types deduplicate into 1 entry with 4 sorted specializations"
	twin1 := LLVMAOTPragmaPlugin
		         compile: 'copyW: src into: dst
	<llvmAot>
	<llvmAotType: #src as: #WordArray>
	<llvmAotType: #dst as: #WordArray>
	<llvmAotVectorize>
	1 to: src size do: [ :i | dst at: i put: (src at: i) ].
	^ dst'
		         in: Object.
	twin2 := LLVMAOTPragmaPlugin
		         compile: 'copyF64: src into: dst
	<llvmAot>
	<llvmAotType: #src as: #Float64Array>
	<llvmAotType: #dst as: #Float64Array>
	<llvmAotVectorize>
	1 to: src size do: [ :i | dst at: i put: (src at: i) ].
	^ dst'
		         in: Object.
	twin3 := LLVMAOTPragmaPlugin
		         compile: 'copyF32: src into: dst
	<llvmAot>
	<llvmAotType: #src as: #Float32Array>
	<llvmAotType: #dst as: #Float32Array>
	<llvmAotVectorize>
	1 to: src size do: [ :i | dst at: i put: (src at: i) ].
	^ dst'
		         in: Object.
	twin4 := LLVMAOTPragmaPlugin
		         compile: 'copyB: src into: dst
	<llvmAot>
	<llvmAotType: #src as: #ByteArray>
	<llvmAotType: #dst as: #ByteArray>
	1 to: src size do: [ :i | dst at: i put: (src at: i) ].
	^ dst'
		         in: Object.
	"Same-type twin for ByteArray carrying <llvmAotVectorize> merges via opt-in OR union"
	twinVecDup := LLVMAOTPragmaPlugin
		              compile: 'copyBVec: src into: dst
	<llvmAot>
	<llvmAotType: #src as: #ByteArray>
	<llvmAotType: #dst as: #ByteArray>
	<llvmAotVectorize>
	1 to: src size do: [ :i | dst at: i put: (src at: i) ].
	^ dst'
		              in: Object.

	expDedup := LLVMAOTProfileExporter
		            forMethods: { twin1. twin2. twin3. twin4. twinVecDup }
		            target: #all
		            sourceTag: 'vec-dedup'.
	self assert: expDedup entries size equals: 1.
	self assert: expDedup skipped isEmpty.
	entry := expDedup entries first.
	self assert: (entry at: 'aliases') size equals: 5.
	specs := entry at: 'specializations'.
	self assert: specs size equals: 4.
	self assert: (specs first at: 'types') equals: (Dictionary newFrom: { '0' -> 'ByteArray'. '1' -> 'ByteArray' }).
	self assert: (specs first at: 'vectorize').
	self assert: (specs second at: 'types') equals: (Dictionary newFrom: { '0' -> 'Float32Array'. '1' -> 'Float32Array' }).
	self assert: (specs second at: 'vectorize').
	self assert: (specs third at: 'types') equals: (Dictionary newFrom: { '0' -> 'Float64Array'. '1' -> 'Float64Array' }).
	self assert: (specs third at: 'vectorize').
	self assert: (specs fourth at: 'types') equals: (Dictionary newFrom: { '0' -> 'WordArray'. '1' -> 'WordArray' }).
	self assert: (specs fourth at: 'vectorize').

	jsonDedup := expDedup toJSONString.
	self assert: (jsonDedup includesSubstring: '"method_count": 1').
	self assert: (jsonDedup includesSubstring: '"0": "ByteArray"').
	self assert: (jsonDedup includesSubstring: '"0": "Float32Array"').
	self assert: (jsonDedup includesSubstring: '"0": "Float64Array"').
	self assert: (jsonDedup includesSubstring: '"0": "WordArray"')
]

{ #category : 'tests' }
LLVMAOTVectorizationTest >> testVectorizeCompositionWithInlineSelf [
	"Composing <llvmInlineSelf:> with <llvmAot>, numeric array <llvmAotType:as:>, and <llvmAotVectorize> collapses helper calls into a single Pass 3 AOT-eligible method exporting a specialization with ""vectorize"": true, and matches reference Smalltalk execution"

	| cls cm exporter entry spec a b out expected |
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMAOTVecInlineFixture.
	cls compile: 'combineElem: x with: y scale: k
	^ x * k + y'.
	cls compile: 'inlinedAxpy: a scale: k plus: b into: c
	<llvmInlineSelf: #(combineElem:with:scale:) mode: #unchecked>
	<llvmAot>
	<llvmAotType: #a as: #Float64Array>
	<llvmAotType: #k as: #SmallFloat64>
	<llvmAotType: #b as: #Float64Array>
	<llvmAotType: #c as: #Float64Array>
	<llvmAotVectorize>
	1 to: a size do: [ :i |
		c at: i put: (self combineElem: (a at: i) with: (b at: i) scale: k) ].
	^ c'.

	cm := cls >> #inlinedAxpy:scale:plus:into:.
	"Helper was actually inlined with zero closure allocations"
	self deny: (cm literals includes: #combineElem:with:scale:).
	self assert: (LLVMCompiler aotEligibilityFor: cm) isEligible.
	self assert: (LLVMCompiler aotEligibilityFor: cm) hasBackwardJump.
	self assert: (LLVMCompiler inlineSelfAnnotatedMethods includes: cm).
	self assert: (LLVMCompiler aotAnnotatedMethods includes: cm).

	exporter := LLVMAOTProfileExporter forMethods: { cm } target: #all sourceTag: 'vec-inline'.
	self assert: exporter entries size equals: 1.
	self assert: exporter skipped isEmpty.
	entry := exporter entries first.
	spec := (entry at: 'specializations') first.
	self
		assert: (spec at: 'types')
		equals: (Dictionary newFrom: {
				 '0' -> 'Float64Array'.
				 '1' -> 'SmallFloat64'.
				 '2' -> 'Float64Array'.
				 '3' -> 'Float64Array' }).
	self assert: (spec at: 'vectorize').

	a := Float64Array withAll: #( 1.0 -2.5 4.25 0.0 10.5 ).
	b := Float64Array withAll: #( 0.5 3.0 -1.25 -0.0 2.0 ).
	out := Float64Array new: 5.
	expected := Float64Array new: 5.
	1 to: 5 do: [ :i | expected at: i put: (a at: i) * 2.0 + (b at: i) ].
	self assert: (cls new inlinedAxpy: a scale: 2.0 plus: b into: out) == out.
	self assertFloat64Array: out bitExactEquals: expected
]

{ #category : 'tests' }
LLVMAOTVectorizationTest >> testWordArrayCorpusEquivalence [
	"Pure-Smalltalk reference equivalence for WordArray xor, mask, copy, and sum across edge lengths, head/tail unsigned 32-bit boundaries, aliasing, full/negative/wide masks, and mismatched lengths"

	| cls obj rng mask maskSample |
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMAOTVecWordFixture.
	self installCorpusIn: cls.
	obj := cls new.
	rng := Random seed: 50503.
	mask := 16rF0F00F0F.

	self class corpusTestLengths do: [ :n |
		| a b outXor refXor aliasedXor outMask refMask outCopy refCopy aliasedCopy refSum |
		a := WordArray new: n.
		b := WordArray new: n.
		1 to: n do: [ :i |
			| hi lo |
			hi := (rng nextInteger: 65536) - 1.
			lo := (rng nextInteger: 65536) - 1.
			a at: i put: ((hi bitShift: 16) bitOr: lo).
			hi := (rng nextInteger: 65536) - 1.
			lo := (rng nextInteger: 65536) - 1.
			b at: i put: ((hi bitShift: 16) bitOr: lo) ].
		n >= 5 ifTrue: [
			a at: 1 put: 0; at: 2 put: 1; at: 3 put: 16r7FFFFFFF; at: 4 put: 16r80000000; at: 5 put: 16rFFFFFFFF.
			b at: 1 put: 16rFFFFFFFF; at: 2 put: 16r80000000; at: 3 put: 16r7FFFFFFF; at: 4 put: 1; at: 5 put: 0 ].
		"Populate tail boundary values so scalar epilogue lanes are always exercised"
		n >= 1 ifTrue: [ a at: n put: 16rFFFFFFFF. b at: n put: 0 ].
		n >= 2 ifTrue: [ a at: n - 1 put: 16r80000000. b at: n - 1 put: 1 ].
		n >= 3 ifTrue: [ a at: n - 2 put: 16r7FFFFFFF. b at: n - 2 put: 16r7FFFFFFF ].
		n >= 4 ifTrue: [ a at: n - 3 put: 0. b at: n - 3 put: 16rFFFFFFFF ].

		outXor := WordArray new: n.
		refXor := WordArray new: n.
		1 to: n do: [ :i | refXor at: i put: ((a at: i) bitXor: (b at: i)) ].
		self assert: (obj wordXor: a with: b into: outXor) == outXor.
		self assert: outXor equals: refXor.

		"Aliased self-xor: wordXor: a with: a into: a -> all zeros"
		aliasedXor := a copy.
		self assert: (obj wordXor: aliasedXor with: aliasedXor into: aliasedXor) == aliasedXor.
		self assert: aliasedXor equals: (WordArray new: n).

		outMask := WordArray new: n.
		refMask := WordArray new: n.
		1 to: n do: [ :i | refMask at: i put: ((a at: i) bitAnd: mask) ].
		self assert: (obj wordMask: a with: mask into: outMask) == outMask.
		self assert: outMask equals: refMask.

		outCopy := WordArray new: n.
		refCopy := a copy.
		self assert: (obj wordCopy: a into: outCopy) == outCopy.
		self assert: outCopy equals: refCopy.

		"Aliased self-copy: wordCopy: a into: a"
		aliasedCopy := a copy.
		self assert: (obj wordCopy: aliasedCopy into: aliasedCopy) == aliasedCopy.
		self assert: aliasedCopy equals: refCopy.

		refSum := 0.
		1 to: n do: [ :i | refSum := refSum + (a at: i) ].
		self assert: (obj wordSum: a) equals: refSum ].

	"High-bit unsigned sum (no signed-32 overflow)"
	self
		assert: (obj wordSum: (WordArray with: 16rFFFFFFFF with: 16r80000000 with: 16r7FFFFFFF))
		equals: 16rFFFFFFFF + 16r80000000 + 16r7FFFFFFF.

	"Full 32-bit, negative, and >32-bit masks match Smalltalk bitAnd: semantics across multi-chunk and tail lanes"
	maskSample := WordArray new: 257.
	1 to: 257 do: [ :i | maskSample at: i put: ((i * 2654435761) bitAnd: 16rFFFFFFFF) ].
	maskSample at: 1 put: 0; at: 2 put: 1; at: 3 put: 16r7FFFFFFF; at: 4 put: 16r80000000; at: 5 put: 16rFFFFFFFF.
	maskSample at: 254 put: 0; at: 255 put: 16r7FFFFFFF; at: 256 put: 16r80000000; at: 257 put: 16rFFFFFFFF.
	#( 16rFFFFFFFF -1 -16 16r1FFFFFFFF 16r100000000 ) do: [ :m |
		| outM refM |
		outM := WordArray new: maskSample size.
		refM := WordArray new: maskSample size.
		1 to: maskSample size do: [ :i | refM at: i put: ((maskSample at: i) bitAnd: m) ].
		self assert: (obj wordMask: maskSample with: m into: outM) == outM.
		self assert: outM equals: refM ].

	"Mismatched lengths signal SubscriptOutOfBounds"
	self
		should: [ obj wordXor: (WordArray new: 17) with: (WordArray new: 5) into: (WordArray new: 17) ]
		raise: SubscriptOutOfBounds.
	self
		should: [ obj wordXor: (WordArray new: 17) with: (WordArray new: 17) into: (WordArray new: 5) ]
		raise: SubscriptOutOfBounds.
	self
		should: [ obj wordXor: (WordArray new: 260) with: (WordArray new: 260) into: (WordArray new: 257) ]
		raise: SubscriptOutOfBounds
]
