"
I test `LLVMAOTEligibility` and `LLVMCompiler class>>#aotEligibilityFor:` against the exact Pass 3 Offline Whole-Method AOT validation rules of `pharo-vm` (`LLVMAOTProfileCompiler`).
"
Class {
	#name : 'LLVMAOTEligibilityTest',
	#superclass : 'TestCase',
	#instVars : [
		'temporaryGlobalClasses'
	],
	#category : 'LLVM-Compiler-Tests',
	#package : 'LLVM-Compiler-Tests'
}

{ #category : 'helpers' }
LLVMAOTEligibilityTest >> newNamedSubclassOf: aSuperclass named: aSymbol classVarNames: cvarNames [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old | old removeFromSystem ].
	cls := (aSuperclass << aSymbol
		        sharedVariables: cvarNames;
		        package: 'LLVM-Compiler-Tests-Temp') install.
	temporaryGlobalClasses add: cls.
	^ cls
]

{ #category : 'running' }
LLVMAOTEligibilityTest >> setUp [

	super setUp.
	temporaryGlobalClasses := OrderedCollection new
]

{ #category : 'running' }
LLVMAOTEligibilityTest >> tearDown [

	temporaryGlobalClasses ifNotNil: [
		temporaryGlobalClasses reverseDo: [ :cls |
			(Smalltalk globals at: cls name ifAbsent: [ nil ]) == cls ifTrue: [
				cls removeFromSystem ] ] ].
	temporaryGlobalClasses := nil.
	super tearDown
]

{ #category : 'tests' }
LLVMAOTEligibilityTest >> testContentHashIsDeterministic64BitFNV1a [

	| clsA clsB cmA cmB cmC repA repB repC |
	clsA := Object newAnonymousSubclass.
	clsB := Object newAnonymousSubclass.
	cmA := clsA compiler source: 'addOne: x ^ x + 1'; compile.
	cmB := clsB compiler source: 'addOne: x ^ x + 1'; compile.
	cmC := clsA compiler source: 'addTwo: x ^ x + 2'; compile.

	repA := LLVMCompiler aotEligibilityFor: cmA.
	repB := LLVMCompiler aotEligibilityFor: cmB.
	repC := LLVMCompiler aotEligibilityFor: cmC.

	self assert: repA isEligible.
	self assert: repB isEligible.
	self assert: repC isEligible.
	self assert: repA contentHash equals: repB contentHash.
	self deny: repA contentHash = repC contentHash.
	self assert: (repA contentHash between: 0 and: 16rFFFFFFFFFFFFFFFF).
	self assert: repA contentHashHex size equals: 18.
	self assert: (repA contentHashHex beginsWith: '0x').

	"Exact fixed test vector of the former Python tool extract_aot_profile.py"
	self
		assert: (LLVMAOTEligibility
				 fnv1a64ForHeaderOop: 16r8000000000020009
				 bytecodes: #[ 76 92 ])
		equals: 16r71A3D087A983B684
]

{ #category : 'tests' }
LLVMAOTEligibilityTest >> testContentHashIgnoresTheSignBitOfTheHeader [
	"Pharo 15 no longer sets the sign bit of the method header (since 2026-11-28). A method must be eligible, and have the same key, with and without it."

	| method twin report twinReport |
	method := Object newAnonymousSubclass compiler source: 'addOne: x ^ x + 1'; compile.
	twin := method copy.
	twin objectAt: 1 put: (method header < 0
			 ifTrue: [ method header - SmallInteger minVal ]
			 ifFalse: [ method header + SmallInteger minVal ]).
	self deny: twin header < 0 equals: method header < 0.

	report := LLVMCompiler aotEligibilityFor: method.
	twinReport := LLVMCompiler aotEligibilityFor: twin.
	self assert: report isEligible.
	self assert: twinReport isEligible.
	self assert: twinReport contentHash equals: report contentHash
]

{ #category : 'tests' }
LLVMAOTEligibilityTest >> testDerivedProfileFieldsComeFromTheHeaderOop [

	| method |
	method := Integer >> #gcd:.
	self
		assert: (LLVMAOTEligibility
				 derivedFieldsForHeaderOop: (LLVMAOTEligibility headerOopForMethod: method)
				 bytecodeSize: 17)
		equals: {
				('num_args' -> method numArgs).
				('num_temps' -> method numTemps).
				('num_literals' -> method numLiterals).
				('bc_start' -> (method initialPC + 7)).
				('bc_len' -> 17) }
]

{ #category : 'tests' }
LLVMAOTEligibilityTest >> testKeyOfAMethodIsItsHeaderOopAndBytecodes [
	"The header oop is the tagged method header with the sign bit that the VM sets, also on an image whose headers have no sign bit"

	| method headerOop bytecodes |
	method := Integer >> #gcd:.
	headerOop := LLVMAOTEligibility headerOopForMethod: method.
	bytecodes := LLVMAOTEligibility bytecodesOf: method.
	self assert: headerOop >> 63 equals: 1.
	self assert: (headerOop bitAnd: 7) equals: 1.
	self assert: ((headerOop >> 3) bitAnd: 16r7FFF) equals: method numLiterals.
	self assert: ((headerOop >> 27) bitAnd: 16rF) equals: method numArgs.
	self assert: bytecodes size equals: method endPC - method initialPC + 1.
	self assert: bytecodes first equals: (method at: method initialPC).
	self assert: bytecodes last equals: (method at: method endPC).
	self
		assert: (LLVMAOTEligibility hex64: (LLVMAOTEligibility fnv1a64ForHeaderOop: headerOop bytecodes: bytecodes))
		equals: (LLVMAOTEligibility check: method) contentHashHex.
	self assert: (LLVMAOTEligibility hex64: 16rAB) equals: '0x00000000000000ab'
]

{ #category : 'tests' }
LLVMAOTEligibilityTest >> testUint64FromAcceptsIntegersAndHexStringsOnly [

	| parse |
	parse := [ :value | LLVMAOTEligibility uint64From: value ifInvalid: [ #invalid ] ].
	{ 0. 16r8000000000000001. 16rFFFFFFFFFFFFFFFF } do: [ :each |
		self assert: (parse value: each) equals: each.
		self assert: (parse value: (LLVMAOTEligibility hex64: each)) equals: each ].
	self assert: (parse value: '0XaB') equals: 16rAB.
	{ -1. 1 << 64. '0x10000000000000000'. '0x'. 'ab'. '12'. '0xg'. '0x-1'. ''. nil. 1.0.
	'0x' , (String with: (Character codePoint: 16r0661)) } do: [ :each |
		self assert: (parse value: each) equals: #invalid ]
]

{ #category : 'tests' }
LLVMAOTEligibilityTest >> testUninitializedInstancePrintsSafely [

	self assert: (LLVMAOTEligibility new printString includesSubstring: 'LLVMAOTEligibility')
]

{ #category : 'tests' }
LLVMAOTEligibilityTest >> testNonCompiledMethodIsIneligible [

	| report |
	report := LLVMCompiler aotEligibilityFor: 42.
	self deny: report isEligible.
	self assert: (report reasons anySatisfy: [ :r | r includesSubstring: 'Not a CompiledMethod' ]).
	self assert: (report printString includesSubstring: 'ineligible')
]

{ #category : 'tests' }
LLVMAOTEligibilityTest >> testMethodBetween513And1024BytesIsEligible [
	"Pass 3 AOT per-method bytecode cap is 1,024 bytes; methods in 514..1024 bytes are eligible"

	| cls source cm report |
	cls := Object newAnonymousSubclass.
	source := String streamContents: [ :s |
		          s nextPutAll: 'mediumLarge: x'; cr; nextPutAll: '	| a |'; cr; nextPutAll: '	a := x.'; cr.
		          180 timesRepeat: [ s nextPutAll: '	a := a + 1.'; cr ].
		          s nextPutAll: '	^ a' ].
	cm := cls compiler source: source; compile.
	report := LLVMCompiler aotEligibilityFor: cm.
	self assert: (report bytecodeSize between: 514 and: 1024).
	self assert: report isEligible.
	self assert: report reasons isEmpty
]

{ #category : 'tests' }
LLVMAOTEligibilityTest >> testOversizedBytecodeMethodIsIneligible [

	| cls source cm report |
	cls := Object newAnonymousSubclass.
	source := String streamContents: [ :s |
		          s nextPutAll: 'huge: x'; cr; nextPutAll: '	| a |'; cr; nextPutAll: '	a := x.'; cr.
		          270 timesRepeat: [ s nextPutAll: '	a := a + 1.'; cr ].
		          s nextPutAll: '	^ a' ].
	cm := cls compiler source: source; compile.
	report := LLVMCompiler aotEligibilityFor: cm.
	self deny: report isEligible.
	self assert: report bytecodeSize > LLVMAOTEligibility maxBytecodeLength.
	self assert: (report reasons anySatisfy: [ :r | r includesSubstring: 'outside Pass 3 AOT limit' ]).
	self assert: (report reasons anySatisfy: [ :r | r includesSubstring: '1024' ])
]

{ #category : 'tests' }
LLVMAOTEligibilityTest >> testPrimitiveAndQuickPrimitiveMethodsAreIneligible [

	| primReport quickReport |
	primReport := LLVMCompiler aotEligibilityFor: SmallInteger >> #+.
	self deny: primReport isEligible.
	self assert: (primReport reasons anySatisfy: [ :r | r includesSubstring: 'primitive 1' ]).
	self assert: (primReport printString includesSubstring: 'ineligible').

	quickReport := LLVMCompiler aotEligibilityFor: Object >> #yourself.
	self deny: quickReport isEligible.
	self assert: (quickReport reasons anySatisfy: [ :r | r includesSubstring: 'Quick primitive' ])
]

{ #category : 'tests' }
LLVMAOTEligibilityTest >> testPureSmalltalkCoreMethodsAreEligible [

	| gcdReport pointPlusReport maxReport |
	gcdReport := LLVMCompiler aotEligibilityFor: Integer >> #gcd:.
	self assert: gcdReport isEligible.
	self assert: gcdReport reasons isEmpty.
	self assert: gcdReport unsupportedOpcodes isEmpty.
	self assert: gcdReport hasBackwardJump.
	self assert: gcdReport bytecodeSize > 0.
	self assert: gcdReport maxStackDepth > 0.
	self assert: (gcdReport printString includesSubstring: 'eligible').
	self assert: (gcdReport printString includesSubstring: 'loop').

	pointPlusReport := LLVMCompiler aotEligibilityFor: Point >> #+.
	self assert: pointPlusReport isEligible.

	maxReport := LLVMCompiler aotEligibilityFor: Magnitude >> #max:.
	self assert: maxReport isEligible
]

{ #category : 'tests' }
LLVMAOTEligibilityTest >> testTailRecursiveTransformedMethodsAreAOTEligibleWithLoop [
	"Both <llvmTailRecursive> (checked) and <llvmTailRecursive: #unchecked> compile to Pass-3-AOT-eligible loops with zero warnings"

	| cls cmPlain cmChecked cmUnchecked repPlain repChecked repUnchecked |
	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMAOTTailRecFixture
		       classVarNames: #(  ).
	cmPlain := cls compiler
		           source: 'sumPlain: n acc: acc
	n = 0 ifTrue: [ ^ acc ].
	^ self sumPlain: n - 1 acc: acc + n';
		           compile.
	cmChecked := LLVMTailRecursionPlugin
		             compile: 'sumChecked: n acc: acc
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ acc ].
	^ self sumChecked: n - 1 acc: acc + n'
		             in: cls.
	cmUnchecked := LLVMTailRecursionPlugin
		               compile: 'sumUnchecked: n acc: acc
	<llvmTailRecursive: #unchecked>
	n = 0 ifTrue: [ ^ acc ].
	^ self sumUnchecked: n - 1 acc: acc + n'
		               in: cls.

	repPlain := LLVMCompiler aotEligibilityFor: cmPlain.
	repChecked := LLVMCompiler aotEligibilityFor: cmChecked.
	repUnchecked := LLVMCompiler aotEligibilityFor: cmUnchecked.

	self assert: repPlain isEligible.
	self deny: repPlain hasBackwardJump.

	self assert: repChecked isEligible.
	self assert: repChecked hasBackwardJump.
	self deny: repChecked hasWarnings.

	self assert: repUnchecked isEligible.
	self assert: repUnchecked hasBackwardJump.
	self deny: repUnchecked hasWarnings
]

{ #category : 'tests' }
LLVMAOTEligibilityTest >> testThisContextAndFullClosureProduceAdvisoryWarnings [

	| cls cmCtx cmClosure repCtx repClosure |
	cls := Object newAnonymousSubclass.
	cmCtx := cls compiler
		         source: 'whoAmI ^ thisContext selector';
		         compile.
	cmClosure := cls compiler
		             source: 'makeAdder: n ^ [ :x | x + n ]';
		             compile.

	repCtx := LLVMCompiler aotEligibilityFor: cmCtx.
	self assert: repCtx isEligible.
	self assert: repCtx hasWarnings.
	self assert: (repCtx warnings anySatisfy: [ :w | w includesSubstring: 'thisContext' ]).

	repClosure := LLVMCompiler aotEligibilityFor: cmClosure.
	self assert: repClosure isEligible.
	self assert: repClosure hasWarnings.
	self assert: (repClosure warnings anySatisfy: [ :w | w includesSubstring: 'closure' ])
]

{ #category : 'tests' }
LLVMAOTEligibilityTest >> testExtendedSendWithEightOrMoreArgumentsIsEligible [
	"SistaV1 extB (0..31) on extSend (opcode 234) enables 8+ argument sends in Pass 3 AOT"

	| cls cm9 cm10 rep9 rep10 bc9 bc10 negCheck bigCheck |
	cls := Object newAnonymousSubclass.
	cm9 := cls compiler
		       source: 'callNine: a1 b: a2 c: a3 d: a4 e: a5 f: a6 g: a7 h: a8 i: a9
	^ self a: a1 b: a2 c: a3 d: a4 e: a5 f: a6 g: a7 h: a8 i: a9';
		       compile.
	cm10 := cls compiler
		        source: 'callTen: a1 b: a2 c: a3 d: a4 e: a5 f: a6 g: a7 h: a8 i: a9 j: a10
	^ self a: a1 b: a2 c: a3 d: a4 e: a5 f: a6 g: a7 h: a8 i: a9 j: a10';
		        compile.

	"Confirm OpalCompiler actually emitted extB (225) + extSend (234)"
	bc9 := (cm9 initialPC to: cm9 endPC) collect: [ :i | cm9 at: i ] as: ByteArray.
	bc10 := (cm10 initialPC to: cm10 endPC) collect: [ :i | cm10 at: i ] as: ByteArray.
	self assert: (bc9 includes: 225).
	self assert: (bc9 includes: 234).
	self assert: (bc10 includes: 225).
	self assert: (bc10 includes: 234).

	rep9 := LLVMCompiler aotEligibilityFor: cm9.
	self assert: rep9 isEligible.
	self assert: rep9 reasons isEmpty.
	self assert: rep9 maxStackDepth equals: 10.

	rep10 := LLVMCompiler aotEligibilityFor: cm10.
	self assert: rep10 isEligible.
	self assert: rep10 reasons isEmpty.
	self assert: rep10 maxStackDepth equals: 11.

	"Out-of-range extB (< 0 or > 31) on op 234 MUST be rejected (as LLVMAOTProfileCompiler does)"
	negCheck := LLVMAOTEligibility new.
	negCheck decodeBytecodes: #[ 76 64 225 255 234 0 92 ].
	self deny: negCheck isEligible.
	self assert: (negCheck reasons anySatisfy: [ :r | r includesSubstring: 'expected 0..31' ]).

	bigCheck := LLVMAOTEligibility new.
	bigCheck decodeBytecodes: #[ 76 64 225 32 234 0 92 ].
	self deny: bigCheck isEligible.
	self assert: (bigCheck reasons anySatisfy: [ :r | r includesSubstring: 'expected 0..31' ])
]

{ #category : 'tests' }
LLVMAOTEligibilityTest >> testUnsupportedStoreIntoLiteralVariableIsIneligible [
	"Storing into a class variable emits SistaV1 popIntoLiteralVariable (241) or storeIntoLiteralVariable (244), which Pass 3 AOT rejects"

	| cls cm report |
	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMAOTClassVarFixture
		       classVarNames: #( #Counter ).
	cm := cls compiler
		      source: 'bump
	Counter := (Counter ifNil: [ 0 ]) + 1.
	^ Counter';
		      compile.
	report := LLVMCompiler aotEligibilityFor: cm.
	self deny: report isEligible.
	self assert: (report unsupportedOpcodes anySatisfy: [ :op | op = 241 or: [ op = 244 ] ])
]
