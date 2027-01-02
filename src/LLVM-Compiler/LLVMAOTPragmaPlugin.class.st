"
I am an OpalCompiler AST plugin (`LLVMPragmaPlugin`) that validates declarative Pass 3 Offline Whole-Method AOT pragmas targeting `pharo-vm`:

Supported pragma forms:

```smalltalk
hotKernel: x
	<llvmAot>
	<llvmAotType: #self as: #ByteArray>
	<llvmAotType: #x as: #SmallInteger>
	<llvmAotUnroll: 4>
	<llvmAotVectorize>
	...

wasmOnlyKernel: x
	<llvmAot: #wasm>
	...

nativeOnlyKernel: x
	<llvmAot: #native>
	...
```

- `<llvmAot>` (equivalent to `<llvmAot: #all>`): include the method in Pass 3 AOT profiles for both native (`x86_64`, `aarch64`) and WebAssembly (`wasm64`) builds.
- `<llvmAot: #native>`: include only for native Pass 3 AOT builds.
- `<llvmAot: #wasm>`: include only for WebAssembly Pass 3 AOT builds.
- `<llvmAotType: #param as: #TypeName>`: specialize Pass 3 AOT codegen on `#self` or a method argument name for one of `#SmallInteger`, `#SmallFloat64`, `#Array`, `#ByteArray`, `#ByteString`, `#Float32Array`, `#Float64Array`, `#WordArray`.
- `<llvmAotUnroll: n>`: attach LLVM loop unroll metadata (`n` in `1..32`, where `1` means `llvm.loop.unroll.disable`).
- `<llvmAotVectorize>`: enable Pass 3 AOT strip-mined auto-vectorization (and attach `llvm.loop.vectorize.enable` loop metadata) for eligible numeric and byte array loops.
- `<llvmFastMath>`: opt in to LLVM fast-math floating-point optimizations (`reassoc contract` etc.); valid either alongside `<llvmAot>`/`<llvmAot:>` or standalone for live ORC compilation.
- `<llvmBranchless>`: opt in to branchless select / `!unpredictable` lowering; valid either alongside `<llvmAot>`/`<llvmAot:>` or standalone for live ORC compilation.
- `<llvmIntrinsic: #kind>`: valid with or without `<llvmAot>`, for the kinds and places listed in `intrinsicPlacements`:
  - `#shufflevector`, `#maskedTail`, `#reduceOr` tag Slang SIMD kernels and are valid on any method;
  - `#ctpop` lets ORC replace a monomorphic send with `@llvm.ctpop.i64`. ORC does this only for `#bitCount` implemented by `SmallInteger` or `Integer`, so it is valid only there. Pass 3 AOT accepts it and ignores it.

I am the only place that decides which pragmas are valid. My instance side reports invalid ones at compile time; my class side (`aotHintsForMethod:` and friends) answers the hints of a compiled method to both consumers, the Pass 3 AOT profile exporter and the ORC lowering (`LLVMAOTSpecializationAndVectorPass`, `LLVMAOTSpeculativeInliner`, `LLVMAOTEscapeAnalyzer`). A method with an invalid pragma, for example one compiled while I was not installed, has no hints for either consumer. In particular `<llvmAotType:as:>`, `<llvmAotUnroll:>` and `<llvmAotVectorize>` need `<llvmAot>` or `<llvmAot:>` for ORC too.

I do not rewrite method bytecodes. At compile time, I attach an Opal error notice (`OCCodeError` on Pharo 14+, `CodeError` on Pharo 12–13) if:
- a method has duplicate `<llvmAot>` / `<llvmAot:>` pragmas;
- `<llvmAot:>` is given a target other than `#all`, `#native`, or `#wasm`;
- `<llvmAot>` is placed on a `<primitive: ...>` method (Pass 3 AOT compiles pure Smalltalk methods only);
- `<llvmAotType:as:>`, `<llvmAotUnroll:>`, or `<llvmAotVectorize>` is used without `<llvmAot>` or `<llvmAot:>`;
- `<llvmAotType:as:>` uses a non-Symbol parameter, a local temporary or unknown name (not `#self` or a method argument), an unsupported or non-Symbol type name, a duplicate parameter, or a `#self` type incompatible with `methodClass`;
- `<llvmAotUnroll:>` is duplicated or outside `1..32` (or non-integer);
- `<llvmAotVectorize>`, `<llvmFastMath>`, or `<llvmBranchless>` is duplicated;
- `<llvmIntrinsic:>` names an unknown kind, or a kind that has no effect on this method (see `intrinsicPlacements`).

Combined with `<llvmInlineSelf:>` (`110`) and `<llvmTailRecursive>` (`100`), my priority (`90`) runs after both rewrites, so a method carrying those pragmas is rewritten first and then validated for AOT export.
"
Class {
	#name : 'LLVMAOTPragmaPlugin',
	#superclass : 'LLVMPragmaPlugin',
	#category : 'LLVM-Compiler',
	#package : 'LLVM-Compiler'
}

{ #category : 'accessing' }
LLVMAOTPragmaPlugin class >> aotDiscoveryPragmaSelectors [
	"Selectors discovered by offline Pass 3 AOT profile export (excludes standalone ORC-compatible hints like <llvmFastMath> and <llvmBranchless> unless paired with <llvmAot>)."

	^ #( #llvmAot #llvmAot: #llvmAotType:as: #llvmAotUnroll: #llvmAotVectorize )
]

{ #category : 'accessing' }
LLVMAOTPragmaPlugin class >> aotHintPragmaSelectors [

	^ #( #llvmAotType:as: #llvmAotUnroll: #llvmAotVectorize #llvmFastMath #llvmBranchless #simd: #llvmIntrinsic: #llvmStackAlloc: )
]

{ #category : 'accessing' }
LLVMAOTPragmaPlugin class >> aotRequiredHintPragmaSelectors [
	"Hint pragmas that require <llvmAot> or <llvmAot:> on the same method."

	^ #( #llvmAotType:as: #llvmAotUnroll: #llvmAotVectorize )
]

{ #category : 'inspecting' }
LLVMAOTPragmaPlugin class >> aotHintsForMethod: aCompiledMethod [
	"Answer a Dictionary describing validated Pass 3 AOT & codegen hints (#target, #types, #unroll, #vectorize, #fastMath, #branchless), or nil if any pragma is malformed or unresolvable"

	^ self aotHintsForMethod: aCompiledMethod ifInvalid: [ :msg | nil ]
]

{ #category : 'inspecting' }
LLVMAOTPragmaPlugin class >> aotHintsForMethod: aCompiledMethod ifInvalid: invalidBlock [
	"Validate and extract Pass 3 AOT and codegen pragmas from aCompiledMethod, answering a Dictionary (#target, #types, #unroll, #vectorize, #fastMath, #branchless), or the value of invalidBlock with a diagnostic message if malformed or unresolvable"

	| target typePragmas unrollPragmas vecPragmas fastMathPragmas branchlessPragmas simdPragmas intrinsicPragmas stackAllocPragmas typesDict unrollVal vecVal fastMathVal branchlessVal simdVal intrinsicVals stackAllocVals argNames result |
	target := self
		          aotTargetForMethod: aCompiledMethod
		          ifInvalid: [ :msg | ^ invalidBlock value: msg ].
	typePragmas := aCompiledMethod pragmas select: [ :p | p selector == #llvmAotType:as: ].
	unrollPragmas := aCompiledMethod pragmas select: [ :p | p selector == #llvmAotUnroll: ].
	vecPragmas := aCompiledMethod pragmas select: [ :p | p selector == #llvmAotVectorize ].
	fastMathPragmas := aCompiledMethod pragmas select: [ :p | p selector == #llvmFastMath ].
	branchlessPragmas := aCompiledMethod pragmas select: [ :p | p selector == #llvmBranchless ].
	simdPragmas := aCompiledMethod pragmas select: [ :p | p selector == #simd: ].
	intrinsicPragmas := aCompiledMethod pragmas select: [ :p | p selector == #llvmIntrinsic: ].
	stackAllocPragmas := aCompiledMethod pragmas select: [ :p | p selector == #llvmStackAlloc: ].

	(target isNil and: [
		 typePragmas isNotEmpty or: [ unrollPragmas isNotEmpty or: [ vecPragmas isNotEmpty ] ] ])
		ifTrue: [
			^ invalidBlock value:
				  'AOT specialization/loop pragma requires <llvmAot> or <llvmAot:> on the same method' ].

	unrollVal := nil.
	unrollPragmas size > 1 ifTrue: [
		^ invalidBlock value: 'Duplicate <llvmAotUnroll:> pragma' ].
	unrollPragmas size = 1 ifTrue: [
		| u |
		u := unrollPragmas first arguments first.
		(self isValidUnrollCount: u) ifFalse: [
			^ invalidBlock value:
				  'Invalid <llvmAotUnroll:> count: expected an integer in ' , self minUnrollCount asString
				  , '..' , self maxUnrollCount asString , ', got ' , u printString ].
		unrollVal := u ].

	vecVal := false.
	vecPragmas size > 1 ifTrue: [
		^ invalidBlock value: 'Duplicate <llvmAotVectorize> pragma' ].
	vecPragmas size = 1 ifTrue: [ vecVal := true ].

	fastMathVal := false.
	fastMathPragmas size > 1 ifTrue: [
		^ invalidBlock value: 'Duplicate <llvmFastMath> pragma' ].
	fastMathPragmas size = 1 ifTrue: [ fastMathVal := true ].

	branchlessVal := false.
	branchlessPragmas size > 1 ifTrue: [
		^ invalidBlock value: 'Duplicate <llvmBranchless> pragma' ].
	branchlessPragmas size = 1 ifTrue: [ branchlessVal := true ].

	simdVal := nil.
	simdPragmas size > 1 ifTrue: [
		^ invalidBlock value: 'Duplicate <simd:> pragma' ].
	simdPragmas size = 1 ifTrue: [
		| sv |
		sv := simdPragmas first arguments first.
		(self validSimdVectorKinds identityIncludes: sv) ifFalse: [
			^ invalidBlock value:
				  'Invalid <simd:> vector kind: expected one of '
				  , (', ' join: (self validSimdVectorKinds collect: #printString))
				  , ', got ' , sv printString ].
		simdVal := sv ].

	intrinsicVals := OrderedCollection new.
	intrinsicPragmas do: [ :ip |
		| iv |
		iv := ip arguments first.
		(self validIntrinsicKinds identityIncludes: iv) ifFalse: [
			^ invalidBlock value:
				  'Invalid <llvmIntrinsic:> kind: expected one of '
				  , (', ' join: (self validIntrinsicKinds collect: #printString))
				  , ', got ' , iv printString ].
		(self
			 isIntrinsicKind: iv
			 applicableToSelector: aCompiledMethod selector
			 inClass: aCompiledMethod methodClass) ifFalse: [
			^ invalidBlock value: (self misplacedIntrinsicMessageFor: iv) ].
		(intrinsicVals identityIncludes: iv) ifFalse: [ intrinsicVals add: iv ] ].

	stackAllocVals := OrderedCollection new.
	stackAllocPragmas size > 1 ifTrue: [
		^ invalidBlock value: 'Duplicate <llvmStackAlloc:> pragma' ].
	stackAllocPragmas size = 1 ifTrue: [
		| arr |
		arr := stackAllocPragmas first arguments first.
		((arr isKindOf: Array) and: [ arr isNotEmpty ]) ifFalse: [
			^ invalidBlock value:
				  'Invalid <llvmStackAlloc:> argument: expected non-empty Array of class Symbols (#Point, #Rectangle)' ].
		arr do: [ :clsSym |
			(self validStackAllocClasses identityIncludes: clsSym) ifFalse: [
				^ invalidBlock value:
					  'Invalid <llvmStackAlloc:> class: expected #Point or #Rectangle, got ' , clsSym printString ].
			(stackAllocVals identityIncludes: clsSym) ifFalse: [ stackAllocVals add: clsSym ] ] ].

	typesDict := Dictionary new.
	argNames := nil.
	typePragmas do: [ :tp |
		| param typeName paramKey argIdx |
		param := tp arguments first.
		typeName := tp arguments second.
		param isSymbol ifFalse: [
			^ invalidBlock value:
				  'Invalid <llvmAotType:as:> parameter: expected a Symbol (#self or method argument name), got '
				  , param printString ].
		(self validTypeNames identityIncludes: typeName) ifFalse: [
			^ invalidBlock value:
				  'Invalid <llvmAotType:as:> type: expected one of ' , (', ' join: (self validTypeNames collect: #printString))
				  , ', got ' , typeName printString ].
		param == #self
			ifTrue: [
				(self isType: typeName compatibleWithSelfClass: aCompiledMethod methodClass) ifFalse: [
					^ invalidBlock value:
						  'Incompatible <llvmAotType: #self as: #' , typeName asString , '> for '
						  , aCompiledMethod methodClass name asString ].
				paramKey := 'self' ]
			ifFalse: [
				argNames ifNil: [
					aCompiledMethod hasSourceCode ifFalse: [
						^ invalidBlock value:
							  'Cannot resolve <llvmAotType:as:> argument ' , param printString , ' on sourceless method' ].
					argNames := [ aCompiledMethod ast arguments collect: [ :a | a name asSymbol ] ]
						            on: Error
						            do: [ nil ].
					argNames ifNil: [
						^ invalidBlock value:
							  'Cannot parse AST argument names to resolve <llvmAotType:as:> parameter ' , param printString ] ].
				argIdx := argNames indexOf: param ifAbsent: [ 0 ].
				argIdx = 0 ifTrue: [
					^ invalidBlock value:
						  'Parameter ' , param printString , ' is not #self or a method argument' ].
				paramKey := (argIdx - 1) asString ].
		(typesDict includesKey: paramKey) ifTrue: [
			^ invalidBlock value:
				  'Duplicate <llvmAotType:as:> pragma for parameter ' , param printString ].
		typesDict at: paramKey put: typeName asString ].

	result := Dictionary new
		          at: #target put: target;
		          at: #types put: typesDict;
		          at: #unroll put: unrollVal;
		          at: #vectorize put: vecVal;
		          at: #fastMath put: fastMathVal;
		          at: #branchless put: branchlessVal;
		          yourself.
	simdVal ifNotNil: [ result at: #simd put: simdVal ].
	intrinsicVals isNotEmpty ifTrue: [ result at: #intrinsics put: intrinsicVals asArray ].
	stackAllocVals isNotEmpty ifTrue: [ result at: #stackAlloc put: stackAllocVals asArray ].
	^ result
]

{ #category : 'inspecting' }
LLVMAOTPragmaPlugin class >> aotTargetForMethod: aCompiledMethod [
	"Answer #all, #native, or #wasm if aCompiledMethod carries a valid <llvmAot> pragma, or nil otherwise"

	^ self aotTargetForMethod: aCompiledMethod ifInvalid: [ :msg | nil ]
]

{ #category : 'inspecting' }
LLVMAOTPragmaPlugin class >> aotTargetForMethod: aCompiledMethod ifInvalid: invalidBlock [
	"Answer #all, #native, or #wasm for a valid <llvmAot> pragma on aCompiledMethod, nil if no <llvmAot> pragma is present, or the value of invalidBlock with a diagnostic message if malformed or duplicated"

	| selectors matching pragma target |
	selectors := self aotTargetPragmaSelectors.
	matching := aCompiledMethod pragmas select: [ :p | selectors includes: p selector ].
	matching isEmpty ifTrue: [ ^ nil ].
	matching size > 1 ifTrue: [
		^ invalidBlock value: 'Duplicate <llvmAot> pragma' ].
	pragma := matching first.
	pragma selector == #llvmAot ifTrue: [ ^ #all ].
	target := pragma arguments first.
	(self validTargets identityIncludes: target) ifTrue: [ ^ target ].
	^ invalidBlock value:
		  'Invalid <llvmAot:> target: expected #all, #native, or #wasm, got ' , target printString
]

{ #category : 'accessing' }
LLVMAOTPragmaPlugin class >> aotTargetPragmaSelectors [

	^ #( #llvmAot #llvmAot: )
]

{ #category : 'accessing' }
LLVMAOTPragmaPlugin class >> defaultPriority [

	^ 90
]

{ #category : 'constants' }
LLVMAOTPragmaPlugin class >> intrinsicPlacements [
	"Answer an Array of { kind. selector. class names } for every valid <llvmIntrinsic:> kind.
	A nil selector means that the kind is valid on any method (tags of Slang SIMD kernels). Otherwise the kind is an ORC opt-in that LLVMAOTSpeculativeInliner honours only for that selector implemented by one of those classes."

	^ #( #( #shufflevector nil #( ) )
	     #( #maskedTail nil #( ) )
	     #( #reduceOr nil #( ) )
	     #( #ctpop #bitCount #( #SmallInteger #Integer ) ) )
]

{ #category : 'inspecting' }
LLVMAOTPragmaPlugin class >> intrinsicsForMethod: aCompiledMethod [
	"Answer the validated <llvmIntrinsic:> kinds on aCompiledMethod, or an empty Array if absent or if any pragma is invalid"

	| hints |
	hints := self aotHintsForMethod: aCompiledMethod.
	hints ifNil: [ ^ #(  ) ].
	^ hints at: #intrinsics ifAbsent: [ #(  ) ]
]

{ #category : 'testing' }
LLVMAOTPragmaPlugin class >> isIntrinsicKind: aSymbol applicableToSelector: aSelector inClass: aBehavior [
	"Answer whether <llvmIntrinsic: aSymbol> is valid on the method aSelector of aBehavior (nil behaviors are unconstrained)"

	| placement |
	placement := self intrinsicPlacements
		             detect: [ :each | each first == aSymbol ]
		             ifNone: [ ^ false ].
	placement second ifNil: [ ^ true ].
	placement second == aSelector ifFalse: [ ^ false ].
	aBehavior ifNil: [ ^ true ].
	^ placement third anySatisfy: [ :className |
		  (Smalltalk globals at: className ifAbsent: [ nil ]) == aBehavior ]
]

{ #category : 'testing' }
LLVMAOTPragmaPlugin class >> isType: aTypeSymbol compatibleWithSelfClass: aBehavior [
	"Answer whether aTypeSymbol denotes aBehavior or one of its subclasses (traits and nil behaviors are unconstrained)"

	| typeClass |
	aBehavior ifNil: [ ^ true ].
	aBehavior isTrait ifTrue: [ ^ true ].
	typeClass := Smalltalk globals at: aTypeSymbol ifAbsent: [ nil ].
	typeClass ifNil: [ ^ false ].
	^ typeClass == aBehavior or: [ typeClass inheritsFrom: aBehavior ]
]

{ #category : 'testing' }
LLVMAOTPragmaPlugin class >> isValidUnrollCount: anObject [

	^ anObject isInteger and: [
		  anObject >= self minUnrollCount and: [ anObject <= self maxUnrollCount ] ]
]

{ #category : 'testing' }
LLVMAOTPragmaPlugin class >> isBranchlessMethod: aCompiledMethod [
	"Answer whether aCompiledMethod carries a valid <llvmBranchless> pragma"

	| hints |
	hints := self aotHintsForMethod: aCompiledMethod.
	hints ifNil: [ ^ false ].
	^ (hints at: #branchless ifAbsent: [ false ]) == true
]

{ #category : 'testing' }
LLVMAOTPragmaPlugin class >> isFastMathMethod: aCompiledMethod [
	"Answer whether aCompiledMethod carries a valid <llvmFastMath> pragma"

	| hints |
	hints := self aotHintsForMethod: aCompiledMethod.
	hints ifNil: [ ^ false ].
	^ (hints at: #fastMath ifAbsent: [ false ]) == true
]

{ #category : 'testing' }
LLVMAOTPragmaPlugin class >> isVectorizeMethod: aCompiledMethod [
	"Answer whether aCompiledMethod carries a valid <llvmAotVectorize> pragma"

	| hints |
	hints := self aotHintsForMethod: aCompiledMethod.
	hints ifNil: [ ^ false ].
	^ hints at: #vectorize
]

{ #category : 'constants' }
LLVMAOTPragmaPlugin class >> maxUnrollCount [

	^ 32
]

{ #category : 'testing' }
LLVMAOTPragmaPlugin class >> method: aCompiledMethod matchesTarget: aTargetSymbol [
	"Answer whether aCompiledMethod carries a valid <llvmAot> pragma applicable to aTargetSymbol (#all, #native, or #wasm)"

	| declared |
	declared := self aotTargetForMethod: aCompiledMethod.
	declared ifNil: [ ^ false ].
	aTargetSymbol == #all ifTrue: [ ^ true ].
	^ declared == #all or: [ declared == aTargetSymbol ]
]

{ #category : 'constants' }
LLVMAOTPragmaPlugin class >> minUnrollCount [

	^ 1
]

{ #category : 'private' }
LLVMAOTPragmaPlugin class >> misplacedIntrinsicMessageFor: aSymbol [

	| placement |
	placement := self intrinsicPlacements detect: [ :each | each first == aSymbol ].
	^ 'Misplaced <llvmIntrinsic: ' , aSymbol printString , '>: only valid on '
	  , (' or ' join: (placement third collect: [ :className |
				   className asString , '>>' , placement second printString ]))
]

{ #category : 'accessing' }
LLVMAOTPragmaPlugin class >> pragmaSelectors [

	^ #( #llvmAot #llvmAot: #llvmAotType:as: #llvmAotUnroll: #llvmAotVectorize #llvmFastMath #llvmBranchless #simd: #llvmIntrinsic: #llvmStackAlloc: )
]

{ #category : 'inspecting' }
LLVMAOTPragmaPlugin class >> simdKindForMethod: aCompiledMethod [

	| hints |
	hints := self aotHintsForMethod: aCompiledMethod.
	hints ifNil: [ ^ nil ].
	^ hints at: #simd ifAbsent: [ nil ]
]

{ #category : 'inspecting' }
LLVMAOTPragmaPlugin class >> stackAllocClassesForMethod: aCompiledMethod [

	| hints |
	hints := self aotHintsForMethod: aCompiledMethod.
	hints ifNil: [ ^ #(  ) ].
	^ hints at: #stackAlloc ifAbsent: [ #(  ) ]
]

{ #category : 'constants' }
LLVMAOTPragmaPlugin class >> validIntrinsicKinds [

	^ self intrinsicPlacements collect: [ :each | each first ]
]

{ #category : 'constants' }
LLVMAOTPragmaPlugin class >> validSimdVectorKinds [

	^ #( #v16u8 #v4f32 #v2f64 )
]

{ #category : 'constants' }
LLVMAOTPragmaPlugin class >> validStackAllocClasses [

	^ #( #Point #Rectangle )
]

{ #category : 'installing' }
LLVMAOTPragmaPlugin class >> recompileAnnotatedMethods [
	"Declarative validation-only pragma: does not alter bytecode, so install/uninstall requires no mass recompilation"

	^ self
]

{ #category : 'inspecting' }
LLVMAOTPragmaPlugin class >> typeHintsForMethod: aCompiledMethod [
	"Answer a Dictionary mapping 'self' or 0-based argument index strings ('0', '1', ...) to type name Strings, or an empty Dictionary if none or invalid"

	^ self typeHintsForMethod: aCompiledMethod ifInvalid: [ :msg | Dictionary new ]
]

{ #category : 'inspecting' }
LLVMAOTPragmaPlugin class >> typeHintsForMethod: aCompiledMethod ifInvalid: invalidBlock [
	"Answer a Dictionary mapping 'self' or 0-based argument index strings ('0', '1', ...) to type name Strings, or the value of invalidBlock with a diagnostic message if invalid or unresolvable"

	| hints |
	hints := self
		         aotHintsForMethod: aCompiledMethod
		         ifInvalid: [ :msg | ^ invalidBlock value: msg ].
	^ hints at: #types
]

{ #category : 'inspecting' }
LLVMAOTPragmaPlugin class >> unrollCountForMethod: aCompiledMethod [
	"Answer the validated <llvmAotUnroll:> integer (1..32) on aCompiledMethod, or nil if absent or invalid"

	| hints |
	hints := self aotHintsForMethod: aCompiledMethod.
	hints ifNil: [ ^ nil ].
	^ hints at: #unroll
]

{ #category : 'constants' }
LLVMAOTPragmaPlugin class >> validTargets [

	^ #( #all #native #wasm )
]

{ #category : 'constants' }
LLVMAOTPragmaPlugin class >> validTypeNames [

	^ #( #SmallInteger #SmallFloat64 #Array #ByteArray #ByteString #Float32Array #Float64Array #WordArray )
]

{ #category : 'transforming' }
LLVMAOTPragmaPlugin >> transform [

	| aotPragmas typePragmas unrollPragmas vecPragmas fastMathPragmas branchlessPragmas simdPragmas intrinsicPragmas stackAllocPragmas aotRequiredHintPragmas hintPragmas pragma argNode target |
	ast isMethod ifFalse: [ ^ self ].
	(#( #DoIt #DoItIn: ) includes: ast selector) ifTrue: [ ^ self ].

	aotPragmas := self pragmasNamedAnyOf: self class aotTargetPragmaSelectors in: ast.
	typePragmas := self pragmasNamedAnyOf: #( #llvmAotType:as: ) in: ast.
	unrollPragmas := self pragmasNamedAnyOf: #( #llvmAotUnroll: ) in: ast.
	vecPragmas := self pragmasNamedAnyOf: #( #llvmAotVectorize ) in: ast.
	fastMathPragmas := self pragmasNamedAnyOf: #( #llvmFastMath ) in: ast.
	branchlessPragmas := self pragmasNamedAnyOf: #( #llvmBranchless ) in: ast.
	simdPragmas := self pragmasNamedAnyOf: #( #simd: ) in: ast.
	intrinsicPragmas := self pragmasNamedAnyOf: #( #llvmIntrinsic: ) in: ast.
	stackAllocPragmas := self pragmasNamedAnyOf: #( #llvmStackAlloc: ) in: ast.
	aotRequiredHintPragmas := self pragmasNamedAnyOf: self class aotRequiredHintPragmaSelectors in: ast.
	hintPragmas := self pragmasNamedAnyOf: self class aotHintPragmaSelectors in: ast.

	(aotPragmas isEmpty and: [ hintPragmas isEmpty ]) ifTrue: [ ^ self ].

	(aotPragmas isEmpty and: [ aotRequiredHintPragmas isNotEmpty ]) ifTrue: [
		self
			signalCompileError:
				'Pragma <' , aotRequiredHintPragmas first selector , '> requires <llvmAot> or <llvmAot:> on the same method'
			on: aotRequiredHintPragmas first ].

	aotPragmas size > 1 ifTrue: [
		self signalCompileError: 'Duplicate <llvmAot> pragma' on: aotPragmas second ].

	aotPragmas size = 1 ifTrue: [
		pragma := aotPragmas first.
		pragma selector == #llvmAot: ifTrue: [
			argNode := pragma arguments first.
			target := argNode isLiteralNode
				          ifTrue: [ argNode value ]
				          ifFalse: [ nil ].
			(self class validTargets identityIncludes: target) ifFalse: [
				self
					signalCompileError:
						'Invalid <llvmAot:> target: expected #all, #native, or #wasm, got '
						, argNode formattedCode
					on: pragma ] ].
		ast isPrimitive ifTrue: [
			self
				signalCompileError:
					'Cannot mark primitive method with <llvmAot> (Pass 3 AOT compiles pure Smalltalk methods only)'
				on: pragma ] ].

	self validateTypePragmas: typePragmas.
	self validateUnrollPragmas: unrollPragmas.
	self validateVectorizePragmas: vecPragmas.
	self validateFastMathPragmas: fastMathPragmas.
	self validateBranchlessPragmas: branchlessPragmas.
	self validateSimdPragmas: simdPragmas.
	self validateIntrinsicPragmas: intrinsicPragmas.
	self validateStackAllocPragmas: stackAllocPragmas
]

{ #category : 'private' }
LLVMAOTPragmaPlugin >> validateTypePragma: aPragma argNames: argNames seenParams: seenParams methodClass: methodClass [

	| paramNode typeNode param typeName isSelf isArg |
	paramNode := aPragma arguments first.
	typeNode := aPragma arguments second.
	param := paramNode isLiteralNode
		         ifTrue: [ paramNode value ]
		         ifFalse: [ nil ].
	typeName := typeNode isLiteralNode
		            ifTrue: [ typeNode value ]
		            ifFalse: [ nil ].

	param isSymbol ifFalse: [
		self
			signalCompileError:
				'Invalid <llvmAotType:as:> parameter: expected a Symbol (#self or method argument name), got '
				, paramNode formattedCode
			on: aPragma.
		^ self ].

	isSelf := param == #self.
	isArg := isSelf not and: [ argNames identityIncludes: param ].
	(isSelf or: [ isArg ]) ifFalse: [
		self
			signalCompileError: 'Parameter ' , param printString , ' is not #self or a method argument'
			on: aPragma.
		^ self ].

	(seenParams includes: param) ifTrue: [
		self
			signalCompileError: 'Duplicate <llvmAotType:as:> pragma for parameter ' , param printString
			on: aPragma.
		^ self ].
	seenParams add: param.

	(self class validTypeNames identityIncludes: typeName) ifFalse: [
		self
			signalCompileError:
				'Invalid <llvmAotType:as:> type: expected one of '
				, (', ' join: (self class validTypeNames collect: #printString))
				, ', got ' , typeNode formattedCode
			on: aPragma.
		^ self ].

	(isSelf and: [ (self class isType: typeName compatibleWithSelfClass: methodClass) not ]) ifTrue: [
		self
			signalCompileError:
				'Incompatible <llvmAotType: #self as: #' , typeName asString , '> for '
				, methodClass name asString
				, ' (must be ' , methodClass name asString , ' or one of its subclasses)'
			on: aPragma ]
]

{ #category : 'private' }
LLVMAOTPragmaPlugin >> validateTypePragmas: typePragmas [

	| argNames seenParams methodClass |
	typePragmas isEmpty ifTrue: [ ^ self ].
	argNames := ast arguments collect: [ :argNode | argNode name asSymbol ].
	seenParams := IdentitySet new.
	methodClass := ast methodClass.
	typePragmas do: [ :pragma |
		self
			validateTypePragma: pragma
			argNames: argNames
			seenParams: seenParams
			methodClass: methodClass ]
]

{ #category : 'private' }
LLVMAOTPragmaPlugin >> validateUnrollPragmas: unrollPragmas [

	| pragma argNode val |
	unrollPragmas isEmpty ifTrue: [ ^ self ].
	unrollPragmas size > 1 ifTrue: [
		self signalCompileError: 'Duplicate <llvmAotUnroll:> pragma' on: unrollPragmas second.
		^ self ].
	pragma := unrollPragmas first.
	argNode := pragma arguments first.
	val := argNode isLiteralNode
		       ifTrue: [ argNode value ]
		       ifFalse: [ nil ].
	(self class isValidUnrollCount: val) ifFalse: [
		self
			signalCompileError:
				'Invalid <llvmAotUnroll:> count: expected an integer in '
				, self class minUnrollCount asString , '..' , self class maxUnrollCount asString
				, ', got ' , argNode formattedCode
			on: pragma ]
]

{ #category : 'private' }
LLVMAOTPragmaPlugin >> validateBranchlessPragmas: branchlessPragmas [

	branchlessPragmas size > 1 ifTrue: [
		self signalCompileError: 'Duplicate <llvmBranchless> pragma' on: branchlessPragmas second ]
]

{ #category : 'private' }
LLVMAOTPragmaPlugin >> validateFastMathPragmas: fastMathPragmas [

	fastMathPragmas size > 1 ifTrue: [
		self signalCompileError: 'Duplicate <llvmFastMath> pragma' on: fastMathPragmas second ]
]

{ #category : 'private' }
LLVMAOTPragmaPlugin >> validateIntrinsicPragmas: intrinsicPragmas [

	intrinsicPragmas do: [ :pragma |
		| argNode val |
		argNode := pragma arguments first.
		val := argNode isLiteralNode
			       ifTrue: [ argNode value ]
			       ifFalse: [ nil ].
		(self class validIntrinsicKinds identityIncludes: val)
			ifFalse: [
				self
					signalCompileError:
						'Invalid <llvmIntrinsic:> kind: expected one of '
						, (', ' join: (self class validIntrinsicKinds collect: #printString))
						, ', got ' , argNode formattedCode
					on: pragma ]
			ifTrue: [
				(self class
					 isIntrinsicKind: val
					 applicableToSelector: ast selector
					 inClass: ast methodClass) ifFalse: [
					self
						signalCompileError: (self class misplacedIntrinsicMessageFor: val)
						on: pragma ] ] ]
]

{ #category : 'private' }
LLVMAOTPragmaPlugin >> validateSimdPragmas: simdPragmas [

	| pragma argNode val |
	simdPragmas isEmpty ifTrue: [ ^ self ].
	simdPragmas size > 1 ifTrue: [
		self signalCompileError: 'Duplicate <simd:> pragma' on: simdPragmas second.
		^ self ].
	pragma := simdPragmas first.
	argNode := pragma arguments first.
	val := argNode isLiteralNode
		       ifTrue: [ argNode value ]
		       ifFalse: [ nil ].
	(self class validSimdVectorKinds identityIncludes: val) ifFalse: [
		self
			signalCompileError:
				'Invalid <simd:> vector kind: expected one of '
				, (', ' join: (self class validSimdVectorKinds collect: #printString))
				, ', got ' , argNode formattedCode
			on: pragma ]
]

{ #category : 'private' }
LLVMAOTPragmaPlugin >> validateStackAllocPragmas: stackAllocPragmas [

	| pragma argNode val |
	stackAllocPragmas isEmpty ifTrue: [ ^ self ].
	stackAllocPragmas size > 1 ifTrue: [
		self signalCompileError: 'Duplicate <llvmStackAlloc:> pragma' on: stackAllocPragmas second.
		^ self ].
	pragma := stackAllocPragmas first.
	argNode := pragma arguments first.
	val := argNode isLiteralNode
		       ifTrue: [ argNode value ]
		       ifFalse: [ nil ].
	((val isKindOf: Array) and: [ val isNotEmpty ]) ifFalse: [
		self
			signalCompileError:
				'Invalid <llvmStackAlloc:> argument: expected non-empty Array of class Symbols (#Point, #Rectangle), got '
				, argNode formattedCode
			on: pragma.
		^ self ].
	val do: [ :clsSym |
		(self class validStackAllocClasses identityIncludes: clsSym) ifFalse: [
			self
				signalCompileError:
					'Invalid <llvmStackAlloc:> class: expected #Point or #Rectangle, got '
					, clsSym printString
				on: pragma ] ]
]

{ #category : 'private' }
LLVMAOTPragmaPlugin >> validateVectorizePragmas: vecPragmas [

	vecPragmas size > 1 ifTrue: [
		self signalCompileError: 'Duplicate <llvmAotVectorize> pragma' on: vecPragmas second ]
]
