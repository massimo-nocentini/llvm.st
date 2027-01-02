Class {
	#name : 'LLVMXRayModelTest',
	#superclass : 'TestCase',
	#category : 'LLVM-Spec-Tests',
	#package : 'LLVM-Spec-Tests'
}

{ #category : 'tests' }
LLVMXRayModelTest >> testEligibleMethodProducesBytecodeRowsAndMappedLLVMIR [

	| model rows ir slice interval |
	model := LLVMXRayModel forMethod: (SmallInteger >> #gcd:).
	self assert: model isEligible.
	rows := model bytecodeRows.
	self assert: rows isNotEmpty.
	self assert: (rows first at: #pc) equals: 0.
	self assert: (rows first at: #mnemonic) isNotEmpty.

	ir := model irString.
	self assert: (ir includesSubstring: 'define ').
	self assert: (ir includesSubstring: 'pc_0_entry:').

	slice := model irSliceForPC: 0.
	self assert: (slice includesSubstring: 'pc_0_entry:').
	interval := model irSelectionIntervalForPC: 0.
	self assert: interval notNil.
	self assert: interval first >= 1.
	self assert: interval last >= interval first.

	self assert: (model diagnosticsRows anySatisfy: [ :r |
			 r second = 'Verdict' and: [ r third = 'ELIGIBLE' ] ])
]

{ #category : 'tests' }
LLVMXRayModelTest >> testExtAExtBAndPushNewArrayOperandsDecodeAccurately [

	| anon cm model mnemonics extIntDecoder extIntMnemonic src |
	anon := Object newAnonymousSubclass.
	src := String streamContents: [ :s |
		       s nextPutAll: 'xrayExtDecode: x'; cr.
		       s nextPutAll: '	| arr |'; cr.
		       s nextPutAll: '	arr := { -1. 1000. -300 }.'; cr.
		       1 to: 36 do: [ :i |
			       s nextPutAll: '	x sel'; print: i; nextPutAll: ': '; print: i; nextPut: $.; cr ].
		       s nextPutAll: '	^ arr size + Smalltalk size' ].
	anon compile: src.
	cm := anon >> #xrayExtDecode:.
	model := LLVMXRayModel forMethod: cm.
	mnemonics := model bytecodeRows collect: [ :r | r at: #mnemonic ].
	"pushNewArrayPop: 3 (not 131 with pop bit mixed in)"
	self assert: (mnemonics anySatisfy: [ :m | m = 'pushNewArrayPop: 3' ]).
	"Extended send past 32 literals resolves actual selector via extA (not wrapped low 5 bits)"
	self assert: (mnemonics anySatisfy: [ :m | m = 'extSend: #sel35: (1 args)' ]).
	"LiteralVariable prints key only ('Smalltalk'), not entire dictionary"
	self assert: (mnemonics anySatisfy: [ :m |
			 (m includesSubstring: 'Smalltalk') and: [ (m includesSubstring: '->') not ] ]).
	"Signed extB pushInt (225 254 232 212 -> -2*256 + 212 = -300)"
	extIntDecoder := LLVMSistaDecoder new
		                 decodeInstructionsOnlyFromBytecodes: #[ 225 254 232 212 ];
		                 yourself.
	extIntMnemonic := model formatInstruction: extIntDecoder instructions first.
	self assert: extIntMnemonic equals: 'pushInt: -300'
]

{ #category : 'tests' }
LLVMXRayModelTest >> testIneligiblePrimitiveMethodStillShowsDecodedBytecodes [

	| model rows mnemonics |
	model := LLVMXRayModel forMethod: (SmallInteger >> #+).
	self deny: model isEligible.
	self assert: (model irString beginsWith: '; ').
	rows := model bytecodeRows.
	self assert: rows isNotEmpty.
	mnemonics := rows collect: [ :r | r at: #mnemonic ].
	self assert: (mnemonics anySatisfy: [ :m | m = 'callPrimitive: 1' ]).
	self assert: (model diagnosticsRows anySatisfy: [ :r |
			 r second = 'Verdict' and: [ r third = 'INELIGIBLE' ] ])
]

{ #category : 'tests' }
LLVMXRayModelTest >> testMicroBenchmarkRunnerExecutesAndRestoresEngineState [

	| engine wasEnabled runner res |
	engine := LLVMOrcEngine default.
	wasEnabled := engine isAvailable and: [ engine isEnabled ].
	runner := (LLVMMicroBenchmarkRunner
		           engine: engine
		           targetMethod: (SmallInteger >> #gcd:)
		           workload: [ 1071 gcd: 462 ]
		           iterations: 2000)
		          warmupIterations: 200;
		          yourself.
	res := runner run.
	self assert: (res at: #iterations) equals: 2000.
	self assert: (res at: #pass2Ms) > 0.0.
	self assert: (res at: #pass2Result) equals: 21.
	self assert: (res at: #resultsMatch).
	(res at: #orcAvailable) ifTrue: [
		self assert: (res at: #orcMs) > 0.0.
		self assert: (res at: #orcResult) equals: 21.
		self assert: (res at: #orcHits) > 0.
		self assert: engine isEnabled equals: wasEnabled ]
]

{ #category : 'tests' }
LLVMXRayModelTest >> testPragmaAnnotatedAnonymousMethodSurfacesHints [

	| anon cm model rows |
	anon := Object newAnonymousSubclass.
	anon compile: 'xraySample: n
	<llvmAot>
	<llvmJit: #eager>
	| s |
	s := 0.
	1 to: n do: [ :i | s := s + i ].
	^ s'.
	cm := anon >> #xraySample:.
	model := LLVMXRayModel forMethod: cm.
	self assert: model isEligible.
	self assert: model llvmPragmas size equals: 2.
	rows := model diagnosticsRows.
	self assert: (rows anySatisfy: [ :r |
			 r second = '<llvm*> Pragmas' and: [ r third includesSubstring: 'llvmAot' ] ])
]
