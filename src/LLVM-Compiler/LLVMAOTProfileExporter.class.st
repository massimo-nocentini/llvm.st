"
I discover curated Pharo VM hot methods (`curatedMethodSpecs`) and `<llvmAot>` / `<llvmAot: #native|#wasm|#all>` pragma methods, validate them with `LLVMAOTEligibility`, extract M7 `known_send_literals`, deduplicate by `(header_oop, bytecodes)`, merge multiple profile JSONs order-independently, and export a deterministic Pass 3 Offline Whole-Method AOT profile JSON directly consumable by the former Python tool `lower_pass3_aot.py`.

```smalltalk
exporter := LLVMCompiler exportAOTProfileForTarget: #all sourceTag: 'my-app'.
exporter := LLVMAOTProfileExporter forCuratedSystemSourceTag: 'p15'.
exporter := LLVMAOTProfileExporter forCuratedAndPragmaSystemTarget: #all sourceTag: 'p15'.
exporter mergeProfileFileNamed: 'aot_core_profile.json'.
exporter entries.        ""Eligible, deduplicated AOT method dictionaries""
exporter skipped.        ""Skipped methods or entries with reasons""
exporter toJSONString.   ""Exact format_version 1 JSON schema""
exporter writeToFileNamed: 'my_aot_profile.json'.
```

I have zero external JSON library dependencies and enforce `pharo-vm`'s 512-entry `g_aot_htab` limit.
"
Class {
	#name : 'LLVMAOTProfileExporter',
	#superclass : 'Object',
	#instVars : [
		'target',
		'sourceTag',
		'description',
		'maxEntries',
		'nativeCount',
		'wasmCount',
		'entries',
		'baseSkipped',
		'skipped',
		'warnings',
		'byKey',
		'mergeStateByKey',
		'entryOrder'
	],
	#category : 'LLVM-Compiler',
	#package : 'LLVM-Compiler'
}

{ #category : 'constants' }
LLVMAOTProfileExporter class >> curatedMethodSpecs [
	"Ordered registry of curated Pass 3 AOT hot methods: #( className isClassSide selector ).
	Covers benchmarks, core kernel, geometry, collections, strings, streams, and GToolkit/Bloc hot paths."

	^ #(
		#( 'Integer' false #benchmark )
		#( 'Integer' false #benchFib )
		#( 'Integer' false #timesRepeat: )
		#( 'Integer' false #gcd: )
		#( 'Number' false #to:do: )
		#( 'Number' false #asPoint )
		#( 'Number' false #abs )
		#( 'Number' false #negated )
		#( 'Magnitude' false #max: )
		#( 'Magnitude' false #min: )
		#( 'Magnitude' false #min:max: )
		#( 'Magnitude' false #between:and: )
		#( 'SmallInteger' false #maxVal )
		#( 'SmallInteger' false #gcd: )
		#( 'SmallInteger' false #hashMultiply )
		#( 'Float' false #abs )
		#( 'Float' false #negated )
		#( 'Object' false #'=' )
		#( 'Object' false #'~=' )
		#( 'Object' false #yourself )
		#( 'Object' false #isNil )
		#( 'Object' false #notNil )
		#( 'Object' false #isPoint )
		#( 'Object' false #ifNil: )
		#( 'Object' false #ifNotNil: )
		#( 'UndefinedObject' false #isNil )
		#( 'UndefinedObject' false #notNil )
		#( 'UndefinedObject' false #ifNil: )
		#( 'UndefinedObject' false #ifNotNil: )
		#( 'True' false #not )
		#( 'False' false #not )
		#( 'Character' false #'<' )
		#( 'Character' false #'>' )
		#( 'Character' false #'<=' )
		#( 'Character' false #'>=' )
		#( 'Character' false #isDigit )
		#( 'Character' false #isLetter )
		#( 'Character' false #isSeparator )
		#( 'Character' false #isAlphaNumeric )
		#( 'Character' false #isUppercase )
		#( 'Character' false #isLowercase )
		#( 'Character' false #asLowercase )
		#( 'Character' false #asUppercase )
		#( 'Character' false #hash )
		#( 'Point' false #'+' )
		#( 'Point' false #'-' )
		#( 'Point' false #'*' )
		#( 'Point' false #'/' )
		#( 'Point' false #'=' )
		#( 'Point' false #'<' )
		#( 'Point' false #'<=' )
		#( 'Point' false #'>' )
		#( 'Point' false #'>=' )
		#( 'Point' false #max: )
		#( 'Point' false #min: )
		#( 'Point' false #abs )
		#( 'Point' false #negated )
		#( 'Point' false #rounded )
		#( 'Point' false #truncated )
		#( 'Point' false #setX:setY: )
		#( 'Point' false #corner: )
		#( 'Point' false #extent: )
		#( 'Point' false #isPoint )
		#( 'Point' false #asMargin )
		#( 'Point' false #dotProduct: )
		#( 'Point' false #hash )
		#( 'Point' false #isZero )
		#( 'Point' true #x:y: )
		#( 'Rectangle' false #setOrigin:corner: )
		#( 'Rectangle' false #setPoint:point: )
		#( 'Rectangle' false #left )
		#( 'Rectangle' false #right )
		#( 'Rectangle' false #top )
		#( 'Rectangle' false #bottom )
		#( 'Number' false #asMargin )
		#( 'Margin' true #fromNumber: )
		#( 'Margin' true #fromPoint: )
		#( 'Margin' false #fromPoint: )
		#( 'Margin' false #expandRectangle: )
		#( 'Margin' false #insetRectangle: )
		#( 'Rectangle' true #left:right:top:bottom: )
		#( 'Rectangle' false #width )
		#( 'Rectangle' false #height )
		#( 'Rectangle' false #extent )
		#( 'Rectangle' false #containsPoint: )
		#( 'Rectangle' false #intersects: )
		#( 'Rectangle' false #intersect: )
		#( 'Rectangle' false #merge: )
		#( 'Rectangle' false #translateBy: )
		#( 'Rectangle' false #insetBy: )
		#( 'Rectangle' false #expandBy: )
		#( 'Rectangle' false #'=' )
		#( 'Rectangle' true #origin:corner: )
		#( 'Rectangle' true #origin:extent: )
		#( 'Association' true #key:value: )
		#( 'Association' false #key:value: )
		#( 'Association' false #value: )
		#( 'Association' false #'=' )
		#( 'HashedCollection' false #findElementOrNil: )
		#( 'HashedCollection' false #fullCheck )
		#( 'HashedCollection' false #atNewIndex:put: )
		#( 'Dictionary' false #scanFor: )
		#( 'Dictionary' false #at: )
		#( 'Dictionary' false #at:ifAbsent: )
		#( 'Dictionary' false #at:ifPresent: )
		#( 'Dictionary' false #at:ifAbsentPut: )
		#( 'Dictionary' false #at:put: )
		#( 'Dictionary' false #includesKey: )
		#( 'Dictionary' false #associationsDo: )
		#( 'Dictionary' false #keysAndValuesDo: )
		#( 'Dictionary' false #valuesDo: )
		#( 'Dictionary' false #do: )
		#( 'IdentityDictionary' false #scanFor: )
		#( 'Set' false #scanFor: )
		#( 'Set' false #includes: )
		#( 'Set' false #add: )
		#( 'Set' false #do: )
		#( 'Collection' false #inject:into: )
		#( 'SequenceableCollection' false #atAllPut: )
		#( 'SequenceableCollection' false #from:to:put: )
		#( 'SequenceableCollection' false #do: )
		#( 'SequenceableCollection' false #doWithIndex: )
		#( 'SequenceableCollection' false #withIndexDo: )
		#( 'SequenceableCollection' false #collect: )
		#( 'SequenceableCollection' false #inject:into: )
		#( 'SequenceableCollection' false #indexOf:startingAt:ifAbsent: )
		#( 'SequenceableCollection' false #includes: )
		#( 'SequenceableCollection' false #first )
		#( 'SequenceableCollection' false #last )
		#( 'SequenceableCollection' false #isEmpty )
		#( 'SequenceableCollection' false #copyFrom:to: )
		#( 'SequenceableCollection' false #'=' )
		#( 'OrderedCollection' false #addLast: )
		#( 'OrderedCollection' false #add: )
		#( 'OrderedCollection' false #at: )
		#( 'OrderedCollection' false #at:put: )
		#( 'OrderedCollection' false #size )
		#( 'OrderedCollection' false #do: )
		#( 'OrderedCollection' false #isEmpty )
		#( 'OrderedCollection' false #resetTo: )
		#( 'Interval' false #do: )
		#( 'Interval' false #size )
		#( 'Interval' false #at: )
		#( 'String' false #'=' )
		#( 'String' false #beginsWith: )
		#( 'String' false #endsWith: )
		#( 'String' false #findString:startingAt:caseSensitive: )
		#( 'String' false #indexOf:startingAt:ifAbsent: )
		#( 'ByteString' false #'=' )
		#( 'ByteString' false #hash )
		#( 'ByteSymbol' false #'=' )
		#( 'PositionableStream' false #atEnd )
		#( 'PositionableStream' false #peek )
		#( 'PositionableStream' false #position: )
		#( 'ReadStream' false #next )
		#( 'WriteStream' false #nextPut: )
		#( 'WriteStream' false #nextPutAll: )
		#( 'WriteStream' false #contents )
		#( 'BlBounds' false #left:top:right:bottom: )
		#( 'BlBounds' false #origin:extent: )
		#( 'BlBounds' false #origin:corner: )
		#( 'BlBounds' false #width )
		#( 'BlBounds' false #height )
		#( 'BlBounds' false #extent )
		#( 'BlBounds' false #origin )
		#( 'BlBounds' false #corner )
		#( 'BlBounds' false #translateBy: )
		#( 'BlBounds' false #translateX:Y: )
		#( 'BlBounds' false #expandBy: )
		#( 'BlBounds' false #expandByNumber: )
		#( 'BlBounds' false #expandByPoint: )
		#( 'BlBounds' false #expandByMargin: )
		#( 'BlBounds' false #insetBy: )
		#( 'BlBounds' false #merge: )
		#( 'BlBounds' false #intersect: )
		#( 'BlBounds' false #intersects: )
		#( 'BlBounds' false #containsPoint: )
		#( 'BlBounds' false #asRectangle )
		#( 'BlBounds' false #bounds: )
		#( 'BlBounds' false #'=' )
		#( 'BlInsets' false #width )
		#( 'BlInsets' false #height )
		#( 'BlInsets' false #expand: )
		#( 'BlInsets' false #inset: )
		#( 'BlInsets' false #top:right:bottom:left: )
		#( 'BlMatrix2D' false #transformBounds: )
		#( 'BlMatrix2D' false #transformX:Y: )
		#( 'BlMatrix2D' false #transformPoint: )
		#( 'BlMatrix2D' false #multiplyBy: )
		#( 'BlMatrix2D' false #translateByX:Y: )
		#( 'BlMatrix2D' false #scaleByX:Y: )
		#( 'BlMatrix2D' false #isIdentity )
		#( 'BlMatrix2D' false #isPureTranslation )
		#( 'BlMeasurementSpec' false #sizeFor:maxSize: )
		#( 'BlMeasurementSpec' false #isExact )
		#( 'BlMeasurementSpec' false #isAtMost )
		#( 'BlMeasurementSpec' false #isUnspecified )
		#( 'BlMeasurementSpec' false #'=' )
		#( 'BlChildrenArray' false #do: )
		#( 'BlElement' false #childrenDo: )
		#( 'BlElement' false #hasChildren )
		#( 'BlElement' false #isAttachedToSceneGraph )
		#( 'BlElement' false #styles )
		#( 'BlElement' false #userData )
		#( 'BlElement' false #position )
		#( 'BlElement' false #extent )
		#( 'BlElement' false #width )
		#( 'BlElement' false #height )
		#( 'PharoGToolkitParagraph' false #measureLineWidth: )
		#( 'PharoGToolkitParagraph' false #computeLines )
	)
]

{ #category : 'constants' }
LLVMAOTProfileExporter class >> defaultCuratedDescription [

	^ 'Curated core + benchmark + Collections/Strings/Kernel + GToolkit/Bloc hot methods for Pass 3 Offline Whole-Method AOT'
]

{ #category : 'extracting' }
LLVMAOTProfileExporter class >> extractKnownSendLiteralsFrom: aCompiledMethod [
	"Scan user literals (0..numLiterals-3, i.e. 1-based 1..numLiterals-2) of aCompiledMethod for M7 whitelisted known-send selectors and answer an Array of { zeroBasedIndex. selectorString } pairs sorted ascending by index."

	| knownSels litMax result |
	knownSels := self knownSendSelectors.
	litMax := (aCompiledMethod numLiterals - 2) max: 0.
	result := OrderedCollection new.
	1 to: litMax do: [ :li |
		| lit |
		lit := aCompiledMethod literalAt: li.
		(lit isSymbol and: [ knownSels identityIncludes: lit ]) ifTrue: [
			result add: { li - 1. lit asString } ] ].
	^ result asArray
]

{ #category : 'instance creation' }
LLVMAOTProfileExporter class >> forCuratedAndPragmaSystemTarget: aTargetSymbol sourceTag: aTagString [
	"Export all eligible curated methods (in curatedMethodSpecs order) followed by <llvmAot*> pragma methods matching aTargetSymbol (in display-name order)"

	^ self new
		  target: aTargetSymbol;
		  sourceTag: aTagString;
		  description: self defaultCuratedDescription;
		  collectCuratedAndPragmasFromSystem;
		  yourself
]

{ #category : 'instance creation' }
LLVMAOTProfileExporter class >> forCuratedSystemSourceTag: aTagString [
	"Export all eligible curated methods currently installed in the live image, preserving curatedMethodSpecs order"

	^ self new
		  target: #all;
		  sourceTag: aTagString;
		  description: self defaultCuratedDescription;
		  collectCuratedFromSystem;
		  yourself
]

{ #category : 'instance creation' }
LLVMAOTProfileExporter class >> forMethods: aMethodCollection [

	^ self
		  forMethods: aMethodCollection
		  target: #all
		  sourceTag: 'pharo'
]

{ #category : 'instance creation' }
LLVMAOTProfileExporter class >> forMethods: aMethodCollection target: aTargetSymbol sourceTag: aTagString [

	^ self new
		  target: aTargetSymbol;
		  sourceTag: aTagString;
		  collectFromMethods: aMethodCollection;
		  yourself
]

{ #category : 'instance creation' }
LLVMAOTProfileExporter class >> forSystem [

	^ self forSystemTarget: #all sourceTag: 'pharo'
]

{ #category : 'instance creation' }
LLVMAOTProfileExporter class >> forSystemTarget: aTargetSymbol [

	^ self forSystemTarget: aTargetSymbol sourceTag: 'pharo'
]

{ #category : 'instance creation' }
LLVMAOTProfileExporter class >> forSystemTarget: aTargetSymbol sourceTag: aTagString [

	^ self new
		  target: aTargetSymbol;
		  sourceTag: aTagString;
		  collectFromSystem;
		  yourself
]

{ #category : 'constants' }
LLVMAOTProfileExporter class >> knownSendKinds [
	"M7 Layer B whitelisted known-send selectors: selector -> #( kindId expectedNArgs ).
	Must stay in exact sync with LLVMIR_KSEL_* enum in pharo-vm/src/llvmir/src/runtime_bridge.inc."

	^ OrderedDictionary new
		  at: #byteAt: put: #( 0 1 );
		  at: #basicAt: put: #( 1 1 );
		  at: #basicAt:put: put: #( 2 2 );
		  at: #byteAt:put: put: #( 3 2 );
		  at: #bitXor: put: #( 4 1 );
		  at: #min: put: #( 5 1 );
		  at: #max: put: #( 6 1 );
		  at: #between:and: put: #( 7 2 );
		  at: #sqrt put: #( 8 0 );
		  at: #squared put: #( 9 0 );
		  at: #asFloat put: #( 10 0 );
		  yourself
]

{ #category : 'constants' }
LLVMAOTProfileExporter class >> knownSendSelectorStrings [
	"String forms of the 11 M7 Layer B whitelisted selectors (used when validating untrusted JSON without interning symbols)"

	^ #( 'byteAt:' 'basicAt:' 'basicAt:put:' 'byteAt:put:' 'bitXor:' 'min:' 'max:' 'between:and:' 'sqrt' 'squared' 'asFloat' )
]

{ #category : 'constants' }
LLVMAOTProfileExporter class >> knownSendSelectors [
	"Ordered Symbol forms of the 11 M7 Layer B whitelisted selectors"

	^ #( #byteAt: #basicAt: #basicAt:put: #byteAt:put: #bitXor: #min: #max: #between:and: #sqrt #squared #asFloat )
]

{ #category : 'constants' }
LLVMAOTProfileExporter class >> maxEntries [
	"Hard Pass 3 AOT table cap in pharo-vm (runtime_bridge.inc asserts llvmir_aot_table_count <= 512)"

	^ 512
]

{ #category : 'constants' }
LLVMAOTProfileExporter class >> maxSpecializations [
	"Maximum number of <llvmAotType:as:> specializations emitted per method entry"

	^ 4
]

{ #category : 'merging' }
LLVMAOTProfileExporter class >> mergeProfileJSONStrings: aCollectionOfJSONStrings [

	^ self
		  mergeProfileJSONStrings: aCollectionOfJSONStrings
		  maxEntries: self maxEntries
		  description: self defaultCuratedDescription
]

{ #category : 'merging' }
LLVMAOTProfileExporter class >> mergeProfileJSONStrings: aCollectionOfJSONStrings maxEntries: anInteger description: aDescriptionString [
	"Order-independently merge multiple Pass 3 AOT profile JSON strings into a single deterministic exporter"

	| exporter |
	exporter := self new.
	anInteger ifNotNil: [ exporter maxEntries: anInteger ].
	aDescriptionString ifNotNil: [ exporter description: aDescriptionString ].
	aCollectionOfJSONStrings do: [ :jsonString |
		exporter mergeProfileJSON: jsonString ].
	^ exporter
]

{ #category : 'formatting' }
LLVMAOTProfileExporter class >> methodDisplayNameFor: aCompiledMethod [

	| cls |
	cls := aCompiledMethod methodClass.
	cls ifNil: [ ^ 'nil>>#' , aCompiledMethod selector asString ].
	^ (cls isClassSide
		   ifTrue: [ cls instanceSide name asString , ' class' ]
		   ifFalse: [ cls name asString ]) , '>>#' , aCompiledMethod selector asString
]

{ #category : 'extracting' }
LLVMAOTProfileExporter class >> resolveCuratedMethods [
	"Resolve all curatedMethodSpecs currently installed in the live image with primitive = 0, preserving exact curated order and skipping absent classes/selectors/primitives"

	| resolved seen |
	resolved := OrderedCollection new.
	seen := IdentitySet new.
	self curatedMethodSpecs do: [ :spec |
		| cls m |
		cls := Smalltalk globals at: spec first asSymbol ifAbsent: [ nil ].
		cls ifNotNil: [
			spec second ifTrue: [ cls := cls classSide ].
			m := cls compiledMethodAt: spec third ifAbsent: [ nil ].
			(m notNil and: [ m primitive = 0 and: [ (seen includes: m) not ] ]) ifTrue: [
				seen add: m.
				resolved add: m ] ] ].
	^ resolved asArray
]

{ #category : 'formatting' }
LLVMAOTProfileExporter class >> sanitizeIdFor: aMethodName index: zeroBasedIndex [
	"Format deterministic C/LLVM identifier prefix (matching the former Python reference sanitize_id(name, idx))"

	| sanitized inSep idxStr |
	sanitized := String streamContents: [ :s |
		             inSep := true.
		             aMethodName do: [ :ch |
			             (ch isAlphaNumeric and: [ ch codePoint < 128 ])
				             ifTrue: [
					             s nextPut: ch.
					             inSep := false ]
				             ifFalse: [
					             inSep ifFalse: [
						             s nextPut: $_.
						             inSep := true ] ] ] ].
	[ sanitized isNotEmpty and: [ sanitized last = $_ ] ] whileTrue: [
		sanitized := sanitized allButLast ].
	sanitized size > 48 ifTrue: [ sanitized := sanitized copyFrom: 1 to: 48 ].
	idxStr := zeroBasedIndex asString.
	[ idxStr size < 3 ] whileTrue: [ idxStr := '0' , idxStr ].
	^ 'm' , idxStr , '_' , sanitized
]

{ #category : 'formatting' }
LLVMAOTProfileExporter class >> sortedByDisplayName: aMethodCollection [

	^ aMethodCollection sorted: [ :a :b |
		  (self methodDisplayNameFor: a) <= (self methodDisplayNameFor: b) ]
]

{ #category : 'validation' }
LLVMAOTProfileExporter class >> validateKnownSendLiterals: rawValue numLiterals: numLiterals [
	"Validate and normalize optional 'known_send_literals' JSON field.
	User literal indices must be in 0..(numLiterals - 3) (excluding selector and class-binding slots).
	Answer a sorted deduplicated Array of { idx. selectorString } (possibly empty), or nil if malformed."

	| allowed maxUserLit byIdx sortedKeys |
	(rawValue isCollection and: [ rawValue isSequenceable and: [ rawValue isString not ] ]) ifFalse: [ ^ nil ].
	allowed := self knownSendSelectorStrings.
	maxUserLit := (numLiterals - 2) max: 0.
	byIdx := Dictionary new.
	rawValue do: [ :item |
		| idx sel |
		(item isCollection and: [ item isSequenceable and: [ item isString not and: [ item size = 2 ] ] ]) ifFalse: [ ^ nil ].
		idx := item first.
		sel := item second.
		(idx isInteger and: [ idx >= 0 and: [ idx < maxUserLit ] ]) ifFalse: [ ^ nil ].
		(sel isString and: [ allowed includes: sel ]) ifFalse: [ ^ nil ].
		((byIdx includesKey: idx) and: [ (byIdx at: idx) ~= sel ]) ifTrue: [ ^ nil ].
		byIdx at: idx put: sel ].
	sortedKeys := byIdx keys asArray sorted.
	^ sortedKeys collect: [ :k | { k. byIdx at: k } ]
]

{ #category : 'private' }
LLVMAOTProfileExporter >> byteArray: aBytes sortsBefore: bBytes [

	| minLen |
	minLen := aBytes size min: bBytes size.
	1 to: minLen do: [ :i |
		| ab bb |
		ab := aBytes at: i.
		bb := bBytes at: i.
		ab = bb ifFalse: [ ^ ab < bb ] ].
	^ aBytes size <= bBytes size
]

{ #category : 'private' }
LLVMAOTProfileExporter >> canonicalTypeKeyFor: aTypeDict [

	^ String streamContents: [ :s |
		  (self sortedTypeKeysFor: aTypeDict) withIndexDo: [ :k :i |
			  i > 1 ifTrue: [ s nextPut: $, ].
			  s
				  nextPutAll: k;
				  nextPut: $=;
				  nextPutAll: (aTypeDict at: k) ] ]
]

{ #category : 'collecting' }
LLVMAOTProfileExporter >> collectCuratedAndPragmasFromSystem [
	"Collect all curated methods (in curatedMethodSpecs order) followed by <llvmAot*> pragma methods (in display-name order), deduplicating any overlap"

	| curatedMethods seen pragmaMethods |
	self validateRequestedTarget.
	self resetCollectionState.
	curatedMethods := self class resolveCuratedMethods.
	seen := IdentitySet new.
	curatedMethods do: [ :method |
		seen add: method.
		self processMethod: method ].
	pragmaMethods := self discoverSystemPragmaMethods.
	pragmaMethods do: [ :method |
		(seen includes: method) ifFalse: [
			seen add: method.
			self processMethod: method ] ].
	self rebuildEntries
]

{ #category : 'collecting' }
LLVMAOTProfileExporter >> collectCuratedFromSystem [
	"Collect all curated methods currently installed in the live image, preserving exact curatedMethodSpecs order"

	self validateRequestedTarget.
	self resetCollectionState.
	self class resolveCuratedMethods do: [ :method |
		self processMethod: method ].
	self rebuildEntries
]

{ #category : 'collecting' }
LLVMAOTProfileExporter >> collectFromMethods: aMethodCollection [
	"Validate, filter by target, and deduplicate aMethodCollection in deterministic display-name order.
	Methods without an <llvmAot> pragma passed explicitly to forMethods: default to target #all."

	| sorted |
	self validateRequestedTarget.
	self resetCollectionState.

	sorted := self class sortedByDisplayName: aMethodCollection asArray.

	sorted do: [ :method | self processMethod: method ].
	self rebuildEntries
]

{ #category : 'collecting' }
LLVMAOTProfileExporter >> collectFromSystem [
	"Discover all installed local methods bearing Pass 3 <llvmAot*> pragmas on classes and traits registered in Smalltalk globals"

	self collectFromMethods: self discoverSystemPragmaMethods
]

{ #category : 'accessing' }
LLVMAOTProfileExporter >> description [

	^ description
]

{ #category : 'accessing' }
LLVMAOTProfileExporter >> description: aString [

	description := aString
]

{ #category : 'private' }
LLVMAOTProfileExporter >> discoverSystemPragmaMethods [

	| selectors |
	selectors := LLVMAOTPragmaPlugin aotDiscoveryPragmaSelectors.
	^ (LLVMCompiler installedMethodsSelect: [ :method |
		   method pragmas anySatisfy: [ :p | selectors includes: p selector ] ]) asArray
]

{ #category : 'private' }
LLVMAOTProfileExporter >> dropFastMathSharedWithPlainTwins [
	"The VM finds a static entry by method header and bytecodes, and pragmas are in neither. So do not export relaxed arithmetic for a live method when the image has an equal method without <llvmFastMath>, and record a warning."

	| statesByHeader |
	statesByHeader := Dictionary new.
	mergeStateByKey valuesDo: [ :state |
		((state at: #primaryMethod ifAbsent: [ nil ]) notNil and: [ self isFastMathState: state ]) ifTrue: [
			(statesByHeader
				 at: ((state at: #primaryMethod) header bitAnd: SmallInteger maxVal)
				 ifAbsentPut: [ OrderedCollection new ]) add: state ] ].
	statesByHeader ifEmpty: [ ^ self ].
	Smalltalk globals allClassesAndTraits do: [ :classOrTrait |
		{ classOrTrait. classOrTrait classSide } do: [ :behavior |
			behavior methodsDo: [ :method |
				statesByHeader at: (method header bitAnd: SmallInteger maxVal) ifPresent: [ :states |
					states do: [ :state |
						((self isFastMathState: state) and: [
							 self isPlainMethod: method twinOf: (state at: #primaryMethod) ]) ifTrue: [
							state at: #genFastMath put: false.
							(state at: #specsByKey) valuesDo: [ :spec | spec at: #fastMath put: false ].
							warnings add:
								(self class methodDisplayNameFor: (state at: #primaryMethod))
								, ': dropped <llvmFastMath>, because '
								, (self class methodDisplayNameFor: method)
								, ' has the same bytecodes without this pragma' ] ] ] ] ] ]
]

{ #category : 'accessing' }
LLVMAOTProfileExporter >> entries [

	^ entries copy
]

{ #category : 'private' }
LLVMAOTProfileExporter >> entryLabelFor: rawEntry [

	| n |
	rawEntry isDictionary ifFalse: [ ^ '<unnamed>' ].
	n := rawEntry at: 'name' ifAbsent: [ nil ].
	(n isString and: [ n isNotEmpty ]) ifTrue: [ ^ n ].
	^ '<unnamed>'
]

{ #category : 'extracting' }
LLVMAOTProfileExporter >> extractKnownSendLiteralsFrom: aCompiledMethod [

	^ self class extractKnownSendLiteralsFrom: aCompiledMethod
]

{ #category : 'private' }
LLVMAOTProfileExporter >> finalizeEntry: entry fromState: state [

	| specsByKey orderedStates specsOut kselSet genFastMath fromImage |
	entry at: 'sources' put: (state at: #sources) asArray sorted.
	entry at: 'aliases' put: (state at: #aliases) asArray sorted.

	((state at: #genUnrollConflict) not and: [ (state at: #genUnroll) notNil ])
		ifTrue: [ entry at: 'aot_unroll' put: (state at: #genUnroll) ]
		ifFalse: [ entry removeKey: 'aot_unroll' ifAbsent: [  ] ].
	(state at: #genVectorize)
		ifTrue: [ entry at: 'aot_vectorize' put: true ]
		ifFalse: [ entry removeKey: 'aot_vectorize' ifAbsent: [  ] ].
	genFastMath := (state at: #genFastMath ifAbsent: [ false ]) == true.
	fromImage := (state at: #fromImage ifAbsent: [ false ]) == true.
	genFastMath
		ifTrue: [ entry at: 'aot_fast_math' put: true ]
		ifFalse: [ entry removeKey: 'aot_fast_math' ifAbsent: [  ] ].
	(state at: #genBranchless ifAbsent: [ false ])
		ifTrue: [ entry at: 'aot_branchless' put: true ]
		ifFalse: [ entry removeKey: 'aot_branchless' ifAbsent: [  ] ].

	specsByKey := state at: #specsByKey.
	specsByKey isNotEmpty
		ifTrue: [
			orderedStates := specsByKey values asArray sorted: [ :a :b |
				                 self typeMap: (a at: #types) sortsBefore: (b at: #types) ].
			orderedStates size > self class maxSpecializations ifTrue: [
				orderedStates := orderedStates copyFrom: 1 to: self class maxSpecializations ].
			specsOut := orderedStates collect: [ :specState |
				            | spec specFastMath |
				            spec := Dictionary new.
				            spec at: 'types' put: (specState at: #types) copy.
				            ((specState at: #unrollConflict) not and: [ (specState at: #unroll) notNil ])
					            ifTrue: [ spec at: 'unroll' put: (specState at: #unroll) ].
				            (specState at: #vectorize)
					            ifTrue: [ spec at: 'vectorize' put: true ].
				            specFastMath := (specState at: #fastMath ifAbsent: [ false ]) == true.
				            fromImage ifTrue: [ specFastMath := specFastMath and: [ genFastMath ] ].
				            specFastMath
					            ifTrue: [ spec at: 'fastMath' put: true ]
					            ifFalse: [ genFastMath ifTrue: [ spec at: 'fastMath' put: false ] ].
				            (specState at: #branchless ifAbsent: [ false ])
					            ifTrue: [ spec at: 'branchless' put: true ].
				            (specState at: #sources) isNotEmpty ifTrue: [
					            spec at: 'sources' put: (specState at: #sources) asArray sorted ].
				            spec ].
			entry at: 'specializations' put: specsOut ]
		ifFalse: [ entry removeKey: 'specializations' ifAbsent: [  ] ].

	kselSet := state at: #kselSet.
	kselSet
		ifNotNil: [
			| sortedPairs |
			sortedPairs := (kselSet asArray sorted: [ :a :b |
				                a key = b key
					                ifTrue: [ a value <= b value ]
					                ifFalse: [ a key < b key ] ]) collect: [ :assoc |
				               { assoc key. assoc value } ].
			entry at: 'known_send_literals' put: sortedPairs ]
		ifNil: [ entry removeKey: 'known_send_literals' ifAbsent: [  ] ]
]

{ #category : 'private' }
LLVMAOTProfileExporter >> hexDigitValue: aCharacter [

	| cp |
	cp := aCharacter codePoint.
	(cp >= 48 and: [ cp <= 57 ]) ifTrue: [ ^ cp - 48 ].
	(cp >= 65 and: [ cp <= 70 ]) ifTrue: [ ^ cp - 55 ].
	(cp >= 97 and: [ cp <= 102 ]) ifTrue: [ ^ cp - 87 ].
	^ -1
]

{ #category : 'private' }
LLVMAOTProfileExporter >> initialMergeStateForHints: hints sourceTag: effectiveTag alias: aliasName kselSet: kselSet fromImage: fromImageFlag primaryMethod: aCompiledMethodOrNil [

	| typeMap unrollVal vecVal fastMathVal branchlessVal incomingGenUnroll incomingGenVec incomingGenFastMath incomingGenBranchless state |
	typeMap := hints at: #types.
	unrollVal := hints at: #unroll.
	vecVal := hints at: #vectorize.
	fastMathVal := (hints at: #fastMath ifAbsent: [ false ]) == true.
	branchlessVal := (hints at: #branchless ifAbsent: [ false ]) == true.
	incomingGenUnroll := typeMap isEmpty
		                     ifTrue: [ unrollVal ]
		                     ifFalse: [ nil ].
	incomingGenVec := typeMap isEmpty
		                  ifTrue: [ vecVal ]
		                  ifFalse: [ false ].
	"Method-level <llvmFastMath> applies to both generic and specialized variants for Live ORC / Offline AOT parity."
	incomingGenFastMath := fastMathVal.
	incomingGenBranchless := typeMap isEmpty
		                         ifTrue: [ branchlessVal ]
		                         ifFalse: [ false ].
	state := Dictionary new
		         at: #sources put: (Set with: effectiveTag);
		         at: #aliases put: (Set with: aliasName);
		         at: #fromImage put: fromImageFlag;
		         at: #primaryMethod put: aCompiledMethodOrNil;
		         at: #genUnroll put: incomingGenUnroll;
		         at: #genUnrollConflict put: false;
		         at: #genVectorize put: incomingGenVec;
		         at: #genFastMath put: incomingGenFastMath;
		         at: #genBranchless put: incomingGenBranchless;
		         at: #kselSet put: (kselSet ifNotNil: [ kselSet copy ]);
		         at: #specsByKey put: Dictionary new;
		         yourself.
	typeMap isNotEmpty ifTrue: [
		| sigKey |
		sigKey := self canonicalTypeKeyFor: typeMap.
		(state at: #specsByKey) at: sigKey put: (Dictionary new
				 at: #types put: typeMap copy;
				 at: #sources put: (Set with: effectiveTag);
				 at: #fromImage put: fromImageFlag;
				 at: #unroll put: unrollVal;
				 at: #unrollConflict put: false;
				 at: #vectorize put: vecVal;
				 at: #fastMath put: fastMathVal;
				 at: #branchless put: branchlessVal;
				 yourself) ].
	^ state
]

{ #category : 'initialization' }
LLVMAOTProfileExporter >> initialize [

	super initialize.
	target := #all.
	sourceTag := 'pharo'.
	description := 'Declarative <llvmAot> methods exported by llvm.st for Pass 3 Offline Whole-Method AOT'.
	maxEntries := self class maxEntries.
	self resetCollectionState
]

{ #category : 'private' }
LLVMAOTProfileExporter >> isFastMathState: state [

	^ (state at: #genFastMath ifAbsent: [ false ]) == true or: [
		  (state at: #specsByKey) anySatisfy: [ :spec | (spec at: #fastMath ifAbsent: [ false ]) == true ] ]
]

{ #category : 'private' }
LLVMAOTProfileExporter >> isPlainMethod: aCompiledMethod twinOf: anotherMethod [
	"Answer true when aCompiledMethod has the bytecodes of anotherMethod, but not <llvmFastMath>. The headers are already known to be equal."

	| size |
	aCompiledMethod == anotherMethod ifTrue: [ ^ false ].
	size := anotherMethod endPC - anotherMethod initialPC.
	aCompiledMethod endPC - aCompiledMethod initialPC = size ifFalse: [ ^ false ].
	0 to: size do: [ :i |
		(aCompiledMethod at: aCompiledMethod initialPC + i)
		= (anotherMethod at: anotherMethod initialPC + i) ifFalse: [ ^ false ] ].
	^ (aCompiledMethod pragmas anySatisfy: [ :pragma | pragma selector == #llvmFastMath ]) not
]

{ #category : 'private' }
LLVMAOTProfileExporter >> key: kA entry: eA sortsBeforeKey: kB entry: eB [

	| nameA nameB |
	nameA := eA at: 'name'.
	nameB := eB at: 'name'.
	nameA = nameB ifFalse: [ ^ nameA < nameB ].
	kA key = kB key ifFalse: [ ^ kA key < kB key ].
	^ self byteArray: kA value sortsBefore: kB value
]

{ #category : 'accessing' }
LLVMAOTProfileExporter >> maxEntries [

	^ maxEntries
]

{ #category : 'accessing' }
LLVMAOTProfileExporter >> maxEntries: anInteger [

	maxEntries := anInteger
]

{ #category : 'private' }
LLVMAOTProfileExporter >> mergeHints: hints sourceTag: effectiveTag intoState: state [
	"Merge live-image pragma hints into `state`:
	- unroll: nil + v -> v; v + v -> v; v1 + v2 (v1 ~= v2) -> dropped with persistent conflict flag;
	- vectorize / branchless: false/absent + true -> true (opt-in logical OR union);
	- fastMath: live image pragma is authoritative over any prior offline JSON entry; when two live methods share the same key, combine with logical AND so fast-math is never silently widened (dropFastMathSharedWithPlainTwins does the same for live methods that are not exported)."

	| typeMap unrollVal vecVal fastMathVal branchlessVal incomingGenUnroll incomingGenVec incomingGenFastMath incomingGenBranchless wasFromImage |
	typeMap := hints at: #types.
	unrollVal := hints at: #unroll.
	vecVal := hints at: #vectorize.
	fastMathVal := (hints at: #fastMath ifAbsent: [ false ]) == true.
	branchlessVal := (hints at: #branchless ifAbsent: [ false ]) == true.
	incomingGenUnroll := typeMap isEmpty
		                     ifTrue: [ unrollVal ]
		                     ifFalse: [ nil ].
	incomingGenVec := typeMap isEmpty
		                  ifTrue: [ vecVal ]
		                  ifFalse: [ false ].
	incomingGenFastMath := fastMathVal.
	incomingGenBranchless := typeMap isEmpty
		                         ifTrue: [ branchlessVal ]
		                         ifFalse: [ false ].

	self
		mergeUnroll: incomingGenUnroll
		into: state
		key: #genUnroll
		conflictKey: #genUnrollConflict.
	incomingGenVec ifTrue: [ state at: #genVectorize put: true ].
	wasFromImage := (state at: #fromImage ifAbsent: [ false ]) == true.
	wasFromImage
		ifTrue: [
			state
				at: #genFastMath
				put: ((state at: #genFastMath ifAbsent: [ false ]) and: [ incomingGenFastMath ]) ]
		ifFalse: [
			state at: #fromImage put: true.
			state at: #genFastMath put: incomingGenFastMath.
			incomingGenFastMath ifFalse: [
				(state at: #specsByKey) valuesDo: [ :spSt | spSt at: #fastMath put: false ] ] ].
	incomingGenBranchless ifTrue: [ state at: #genBranchless put: true ].

	typeMap isNotEmpty ifTrue: [
		| sigKey specsByKey specState |
		sigKey := self canonicalTypeKeyFor: typeMap.
		specsByKey := state at: #specsByKey.
		specState := specsByKey at: sigKey ifAbsent: [ nil ].
		specState
			ifNil: [
				specsByKey at: sigKey put: (Dictionary new
						 at: #types put: typeMap copy;
						 at: #sources put: (Set with: effectiveTag);
						 at: #fromImage put: true;
						 at: #unroll put: unrollVal;
						 at: #unrollConflict put: false;
						 at: #vectorize put: vecVal;
						 at: #fastMath put: fastMathVal;
						 at: #branchless put: branchlessVal;
						 yourself) ]
			ifNotNil: [
				(specState at: #sources) add: effectiveTag.
				self
					mergeUnroll: unrollVal
					into: specState
					key: #unroll
					conflictKey: #unrollConflict.
				vecVal ifTrue: [ specState at: #vectorize put: true ].
				(specState at: #fromImage ifAbsent: [ false ]) == true
					ifTrue: [
						specState
							at: #fastMath
							put: ((specState at: #fastMath ifAbsent: [ false ]) and: [ fastMathVal ]) ]
					ifFalse: [
						specState at: #fromImage put: true.
						specState at: #fastMath put: fastMathVal ].
				branchlessVal ifTrue: [ specState at: #branchless put: true ] ] ]
]

{ #category : 'private' }
LLVMAOTProfileExporter >> mergeKselSet: incomingKselSet intoState: state [
	"Order-independent intersection merge of known_send_literals (absent = nil = no opinion)"

	| cur |
	incomingKselSet ifNil: [ ^ self ].
	cur := state at: #kselSet.
	cur
		ifNil: [ state at: #kselSet put: incomingKselSet copy ]
		ifNotNil: [ state at: #kselSet put: (cur intersection: incomingKselSet) ]
]

{ #category : 'private' }
LLVMAOTProfileExporter >> mergeNormalizedProfileEntry: normEntry defaultSourceTag: defaultTag [

	| key incomingTarget effectiveDefaultTag inSources inAliases inGenUnroll inGenVec inGenFastMath inGenBranchless inSpecs inKselRaw inKselSet existing name |
	incomingTarget := (normEntry at: 'aot_target' ifAbsent: [ 'all' ]) asSymbol.
	(self methodMatchesRequestedTarget: incomingTarget) ifFalse: [ ^ self ].

	effectiveDefaultTag := (defaultTag isString and: [ defaultTag isNotEmpty ])
		                       ifTrue: [ defaultTag asString ]
		                       ifFalse: [ 'merged' ].
	name := normEntry at: 'name'.
	key := (normEntry at: 'header_oop') -> (normEntry at: 'bytecodes').
	inSources := normEntry at: 'sources' ifAbsent: [ { effectiveDefaultTag } ].
	inSources isEmpty ifTrue: [ inSources := { effectiveDefaultTag } ].
	inAliases := normEntry at: 'aliases' ifAbsent: [ { name } ].
	inAliases isEmpty ifTrue: [ inAliases := { name } ].
	inGenUnroll := normEntry at: 'aot_unroll' ifAbsent: [ nil ].
	inGenVec := (normEntry at: 'aot_vectorize' ifAbsent: [ false ]) == true.
	inGenFastMath := (normEntry at: 'aot_fast_math' ifAbsent: [ false ]) == true.
	inGenBranchless := (normEntry at: 'aot_branchless' ifAbsent: [ false ]) == true.
	inSpecs := normEntry at: 'specializations' ifAbsent: [ #(  ) ].
	inKselRaw := normEntry at: 'known_send_literals' ifAbsent: [ nil ].
	inKselSet := inKselRaw ifNotNil: [
		             (inKselRaw collect: [ :pair | pair first -> pair second ]) asSet ].

	existing := byKey at: key ifAbsent: [ nil ].
	existing
		ifNotNil: [
			| state prevTarget mergedTarget specsByKey genFastMath |
			state := mergeStateByKey at: key.
			prevTarget := (existing at: 'aot_target' ifAbsent: [ 'all' ]) asSymbol.
			mergedTarget := self mergeTarget: prevTarget with: incomingTarget.
			mergedTarget ~= prevTarget ifTrue: [
				existing removeKey: 'aot_target' ifAbsent: [  ] ].

			(state at: #sources) addAll: inSources.
			(state at: #aliases) addAll: inAliases.
			(state at: #fromImage) ifFalse: [
				name < (existing at: 'name') ifTrue: [
					existing at: 'name' put: name ] ].

			self
				mergeUnroll: inGenUnroll
				into: state
				key: #genUnroll
				conflictKey: #genUnrollConflict.
			inGenVec ifTrue: [ state at: #genVectorize put: true ].
			"An entry without a specialization uses its method-level fast math for those types"
			genFastMath := state at: #genFastMath ifAbsent: [ false ].
			(state at: #fromImage) ifFalse: [
				state at: #genFastMath put: (genFastMath and: [ inGenFastMath ]).
				inGenFastMath ifFalse: [
					| inSpecKeys |
					inSpecKeys := inSpecs collect: [ :sp | self canonicalTypeKeyFor: (sp at: 'types') ].
					(state at: #specsByKey) keysAndValuesDo: [ :specKey :specState |
						(inSpecKeys includes: specKey) ifFalse: [ specState at: #fastMath put: false ] ] ] ].
			inGenBranchless ifTrue: [ state at: #genBranchless put: true ].
			self mergeKselSet: inKselSet intoState: state.

			specsByKey := state at: #specsByKey.
			inSpecs do: [ :sp |
				| spTypes sigKey spSources spUnroll spVec spFastMath spBranchless specState |
				spTypes := sp at: 'types'.
				sigKey := self canonicalTypeKeyFor: spTypes.
				spSources := sp at: 'sources' ifAbsent: [ inSources ].
				spSources isEmpty ifTrue: [ spSources := inSources ].
				spUnroll := sp at: 'unroll' ifAbsent: [ nil ].
				spVec := (sp at: 'vectorize' ifAbsent: [ false ]) == true.
				spFastMath := (sp at: 'fastMath' ifAbsent: [ inGenFastMath ]) == true.
				spBranchless := (sp at: 'branchless' ifAbsent: [ false ]) == true.
				specState := specsByKey at: sigKey ifAbsent: [ nil ].
				specState
					ifNil: [
						specsByKey at: sigKey put: (Dictionary new
								 at: #types put: spTypes copy;
								 at: #sources put: spSources asSet;
								 at: #fromImage put: false;
								 at: #unroll put: spUnroll;
								 at: #unrollConflict put: false;
								 at: #vectorize put: spVec;
								 at: #fastMath put: (spFastMath and: [ genFastMath ]);
								 at: #branchless put: spBranchless;
								 yourself) ]
					ifNotNil: [
						(specState at: #sources) addAll: spSources.
						self
							mergeUnroll: spUnroll
							into: specState
							key: #unroll
							conflictKey: #unrollConflict.
						spVec ifTrue: [ specState at: #vectorize put: true ].
						(specState at: #fromImage ifAbsent: [ false ]) ifFalse: [
							specState
								at: #fastMath
								put: ((specState at: #fastMath ifAbsent: [ false ]) and: [ spFastMath ]) ].
						spBranchless ifTrue: [ specState at: #branchless put: true ] ] ] ]
		ifNil: [
			| baseEntry state specsByKey |
			baseEntry := Dictionary new
				             at: 'name' put: name;
				             at: 'header_oop' put: (normEntry at: 'header_oop');
				             at: 'num_args' put: (normEntry at: 'num_args');
				             at: 'num_temps' put: (normEntry at: 'num_temps');
				             at: 'num_literals' put: (normEntry at: 'num_literals');
				             at: 'bc_start' put: (normEntry at: 'bc_start');
				             at: 'bc_len' put: (normEntry at: 'bc_len');
				             at: 'fnv1a_64' put: (normEntry at: 'fnv1a_64');
				             at: 'bytecodes' put: (normEntry at: 'bytecodes');
				             yourself.
			incomingTarget == #all ifFalse: [
				baseEntry at: 'aot_target' put: incomingTarget asString ].

			specsByKey := Dictionary new.
			inSpecs do: [ :sp |
				| spTypes sigKey spSources |
				spTypes := sp at: 'types'.
				sigKey := self canonicalTypeKeyFor: spTypes.
				spSources := sp at: 'sources' ifAbsent: [ inSources ].
				spSources isEmpty ifTrue: [ spSources := inSources ].
				specsByKey at: sigKey put: (Dictionary new
						 at: #types put: spTypes copy;
						 at: #sources put: spSources asSet;
						 at: #fromImage put: false;
						 at: #unroll put: (sp at: 'unroll' ifAbsent: [ nil ]);
						 at: #unrollConflict put: false;
						 at: #vectorize put: ((sp at: 'vectorize' ifAbsent: [ false ]) == true);
						 at: #fastMath put: ((sp at: 'fastMath' ifAbsent: [ inGenFastMath ]) == true);
						 at: #branchless put: ((sp at: 'branchless' ifAbsent: [ false ]) == true);
						 yourself) ].

			state := Dictionary new
				         at: #sources put: inSources asSet;
				         at: #aliases put: inAliases asSet;
				         at: #fromImage put: false;
				         at: #primaryMethod put: nil;
				         at: #genUnroll put: inGenUnroll;
				         at: #genUnrollConflict put: false;
				         at: #genVectorize put: inGenVec;
				         at: #genFastMath put: inGenFastMath;
				         at: #genBranchless put: inGenBranchless;
				         at: #kselSet put: (inKselSet ifNotNil: [ inKselSet copy ]);
				         at: #specsByKey put: specsByKey;
				         yourself.

			byKey at: key put: baseEntry.
			mergeStateByKey at: key put: state.
			entryOrder add: key ]
]

{ #category : 'merging' }
LLVMAOTProfileExporter >> mergeProfileFileNamed: aFilePath [
	"Parse, validate, and merge a Pass 3 AOT profile JSON file on disk into this exporter"

	| ref |
	ref := aFilePath asFileReference.
	ref exists ifFalse: [
		self error: 'AOT profile file not found: ' , aFilePath asString ].
	^ self mergeProfileJSON: ref contents defaultSourceTag: ref basename
]

{ #category : 'merging' }
LLVMAOTProfileExporter >> mergeProfileJSON: aJSONString [
	"Parse, validate, and merge a Pass 3 AOT profile JSON string into this exporter"

	^ self
		  mergeProfileJSON: aJSONString
		  defaultSourceTag: ((sourceTag isString and: [ sourceTag isNotEmpty ])
				   ifTrue: [ sourceTag asString ]
				   ifFalse: [ 'pharo' ])
]

{ #category : 'merging' }
LLVMAOTProfileExporter >> mergeProfileJSON: aJSONString defaultSourceTag: defaultTag [
	"Parse, validate, normalize, and merge every entry from aJSONString into this exporter (order-independent across merged JSON profiles)"

	| profile methods effectiveDefaultTag |
	self validateRequestedTarget.
	effectiveDefaultTag := (defaultTag isString and: [ defaultTag isNotEmpty ])
		                       ifTrue: [ defaultTag asString ]
		                       ifFalse: [ 'merged' ].
	profile := LLVMAOTProfileAuditor parseJSONString: aJSONString.
	profile isDictionary ifFalse: [
		self error: 'AOT profile JSON root must be a JSON object' ].
	(profile at: 'format_version' ifAbsent: [
		 self error: 'AOT profile JSON missing "format_version"' ]) = 1 ifFalse: [
		self error:
			'Unsupported AOT profile format_version: '
			, (profile at: 'format_version') printString ].
	methods := profile at: 'methods' ifAbsent: [
		           self error: 'AOT profile JSON missing "methods" array' ].
	(methods isCollection and: [ methods isSequenceable and: [ methods isString not ] ]) ifFalse: [
		self error: 'AOT profile JSON "methods" field must be an array' ].

	methods do: [ :rawEntry |
		| err norm |
		err := nil.
		norm := self
			        validateAndNormalizeProfileEntry: rawEntry
			        ifInvalid: [ :msg |
				        err := msg.
				        nil ].
		err
			ifNotNil: [
				| entryName |
				entryName := (rawEntry isDictionary and: [ (rawEntry at: 'name' ifAbsent: [ nil ]) isString ])
					             ifTrue: [ rawEntry at: 'name' ]
					             ifFalse: [ '<unnamed>' ].
				baseSkipped add: entryName -> err ]
			ifNil: [
				self mergeNormalizedProfileEntry: norm defaultSourceTag: effectiveDefaultTag ] ].

	self rebuildEntries.
	^ self
]

{ #category : 'private' }
LLVMAOTProfileExporter >> mergeTarget: existingTarget with: newTarget [

	existingTarget == newTarget ifTrue: [ ^ existingTarget ].
	^ #all
]

{ #category : 'private' }
LLVMAOTProfileExporter >> mergeUnroll: incomingUnroll into: aDict key: valKey conflictKey: conflictKey [

	| current |
	incomingUnroll ifNil: [ ^ self ].
	(aDict at: conflictKey) ifTrue: [ ^ self ].
	current := aDict at: valKey.
	current
		ifNil: [ aDict at: valKey put: incomingUnroll ]
		ifNotNil: [
			current = incomingUnroll ifFalse: [
				aDict at: valKey put: nil.
				aDict at: conflictKey put: true ] ]
]

{ #category : 'private' }
LLVMAOTProfileExporter >> methodMatchesRequestedTarget: declaredTarget [

	target == #all ifTrue: [ ^ true ].
	^ declaredTarget == #all or: [ declaredTarget == target ]
]

{ #category : 'private' }
LLVMAOTProfileExporter >> parseCanonicalArgIndex: aString numArgs: numArgs [
	"Parse a canonical non-negative ASCII decimal argument index ('0'..'numArgs-1'), rejecting leading zeros, signs, and non-ASCII digits. Answer the integer index or nil if invalid."

	| idx |
	(aString isString and: [ aString isNotEmpty ]) ifFalse: [ ^ nil ].
	(aString allSatisfy: [ :ch | ch codePoint between: 48 and: 57 ]) ifFalse: [ ^ nil ].
	(aString size > 1 and: [ aString first = $0 ]) ifTrue: [ ^ nil ].
	idx := aString asInteger.
	(idx >= 0 and: [ idx < numArgs ]) ifFalse: [ ^ nil ].
	^ idx
]

{ #category : 'private' }
LLVMAOTProfileExporter >> parseUint64: aValue ifInvalid: aBlock [

	| val |
	aValue isInteger ifTrue: [
		(aValue >= 0 and: [ aValue <= 16rFFFFFFFFFFFFFFFF ]) ifTrue: [ ^ aValue ].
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

{ #category : 'private' }
LLVMAOTProfileExporter >> processMethod: aCompiledMethod [

	| invalidReason rawTarget declaredTarget hints report headerOop headerHex bytecodes key name existing effectiveTag ksels kselSet |
	invalidReason := nil.
	rawTarget := LLVMAOTPragmaPlugin
		             aotTargetForMethod: aCompiledMethod
		             ifInvalid: [ :msg |
			             invalidReason := msg.
			             nil ].
	invalidReason ifNotNil: [
		baseSkipped add: aCompiledMethod -> invalidReason.
		^ self ].
	declaredTarget := rawTarget ifNil: [ #all ].
	(self methodMatchesRequestedTarget: declaredTarget) ifFalse: [ ^ self ].

	hints := LLVMAOTPragmaPlugin
		         aotHintsForMethod: aCompiledMethod
		         ifInvalid: [ :msg |
			         invalidReason := msg.
			         nil ].
	invalidReason ifNotNil: [
		baseSkipped add: aCompiledMethod -> invalidReason.
		^ self ].

	report := LLVMAOTEligibility check: aCompiledMethod.
	report isEligible ifFalse: [
		baseSkipped add: aCompiledMethod -> ('; ' join: report reasons).
		^ self ].

	headerOop := ((aCompiledMethod header bitShift: 3) bitAnd: 16rFFFFFFFFFFFFFFFF) bitOr: 16r8000000000000001.
	headerHex := '0x' , (headerOop printStringBase: 16 length: 16 padded: true) asLowercase.
	bytecodes := ByteArray new: aCompiledMethod endPC - aCompiledMethod initialPC + 1.
	aCompiledMethod initialPC to: aCompiledMethod endPC do: [ :i |
		bytecodes at: i - aCompiledMethod initialPC + 1 put: (aCompiledMethod at: i) ].
	key := headerHex -> bytecodes.
	name := self class methodDisplayNameFor: aCompiledMethod.
	effectiveTag := (sourceTag isString and: [ sourceTag isNotEmpty ])
		                ifTrue: [ sourceTag asString ]
		                ifFalse: [ 'pharo' ].
	ksels := self extractKnownSendLiteralsFrom: aCompiledMethod.
	kselSet := (ksels collect: [ :pair | pair first -> pair second ]) asSet.

	existing := byKey at: key ifAbsent: [ nil ].
	existing
		ifNotNil: [
			| state prevTarget mergedTarget |
			state := mergeStateByKey at: key.
			prevTarget := (existing at: 'aot_target' ifAbsent: [ #all ]) asSymbol.
			mergedTarget := self mergeTarget: prevTarget with: declaredTarget.
			mergedTarget ~= prevTarget ifTrue: [
				existing removeKey: 'aot_target' ifAbsent: [  ] ].
			(state at: #sources) add: effectiveTag.
			(state at: #aliases) add: name.
			self mergeHints: hints sourceTag: effectiveTag intoState: state.
			self mergeKselSet: kselSet intoState: state ]
		ifNil: [
			| entry |
			entry := Dictionary new.
			entry at: 'name' put: name.
			entry at: 'header_oop' put: headerHex.
			entry at: 'num_args' put: aCompiledMethod numArgs.
			entry at: 'num_temps' put: aCompiledMethod numTemps.
			entry at: 'num_literals' put: aCompiledMethod numLiterals.
			entry at: 'bc_start' put: (headerOop bitAnd: 16r3FFF8) + 16.
			entry at: 'bc_len' put: bytecodes size.
			entry at: 'fnv1a_64' put: report contentHashHex.
			entry at: 'bytecodes' put: bytecodes.
			declaredTarget == #all ifFalse: [
				entry at: 'aot_target' put: declaredTarget asString ].
			byKey at: key put: entry.
			mergeStateByKey
				at: key
				put: (self
						 initialMergeStateForHints: hints
						 sourceTag: effectiveTag
						 alias: name
						 kselSet: kselSet
						 fromImage: true
						 primaryMethod: aCompiledMethod).
			entryOrder add: key ]
]

{ #category : 'private' }
LLVMAOTProfileExporter >> rebuildEntries [

	| liveKeys jsonKeys orderedKeys |
	self dropFastMathSharedWithPlainTwins.
	liveKeys := entryOrder select: [ :k | (mergeStateByKey at: k) at: #fromImage ].
	jsonKeys := (entryOrder reject: [ :k | (mergeStateByKey at: k) at: #fromImage ]) asArray sorted: [ :kA :kB |
		            self
			            key: kA
			            entry: (byKey at: kA)
			            sortsBeforeKey: kB
			            entry: (byKey at: kB) ].
	orderedKeys := liveKeys asArray , jsonKeys.

	nativeCount := 0.
	wasmCount := 0.
	entries := OrderedCollection new: (orderedKeys size min: maxEntries * 2).
	skipped := baseSkipped copy.

	orderedKeys do: [ :key |
		| baseEntry state entryTarget needsNative needsWasm |
		baseEntry := byKey at: key.
		state := mergeStateByKey at: key.
		entryTarget := (baseEntry at: 'aot_target' ifAbsent: [ 'all' ]) asSymbol.
		needsNative := entryTarget == #all or: [ entryTarget == #native ].
		needsWasm := entryTarget == #all or: [ entryTarget == #wasm ].
		((needsNative and: [ nativeCount >= maxEntries ]) or: [
			 needsWasm and: [ wasmCount >= maxEntries ] ])
			ifTrue: [
				| skipKey |
				skipKey := (state at: #primaryMethod ifAbsent: [ nil ]) ifNil: [ baseEntry at: 'name' ].
				skipped add:
					skipKey -> ('exceeds maxEntries cap (' , maxEntries asString , ' methods per target)') ]
			ifFalse: [
				| finalEntry |
				needsNative ifTrue: [ nativeCount := nativeCount + 1 ].
				needsWasm ifTrue: [ wasmCount := wasmCount + 1 ].
				finalEntry := baseEntry copy.
				self finalizeEntry: finalEntry fromState: state.
				finalEntry at: 'id' put: (self class sanitizeIdFor: (finalEntry at: 'name') index: entries size).
				entries add: finalEntry ] ]
]

{ #category : 'private' }
LLVMAOTProfileExporter >> resetCollectionState [

	nativeCount := 0.
	wasmCount := 0.
	entries := OrderedCollection new.
	baseSkipped := OrderedCollection new.
	skipped := OrderedCollection new.
	warnings := OrderedCollection new.
	byKey := Dictionary new.
	mergeStateByKey := Dictionary new.
	entryOrder := OrderedCollection new
]

{ #category : 'accessing' }
LLVMAOTProfileExporter >> skipped [

	^ skipped copy
]

{ #category : 'private' }
LLVMAOTProfileExporter >> sortedTypeKeysFor: aTypeDict [

	^ aTypeDict keys asArray sorted: [ :a :b |
		  a = 'self'
			  ifTrue: [ true ]
			  ifFalse: [
				  b = 'self'
					  ifTrue: [ false ]
					  ifFalse: [ a asInteger <= b asInteger ] ] ]
]

{ #category : 'accessing' }
LLVMAOTProfileExporter >> sourceTag [

	^ sourceTag
]

{ #category : 'accessing' }
LLVMAOTProfileExporter >> sourceTag: aString [

	sourceTag := aString
]

{ #category : 'accessing' }
LLVMAOTProfileExporter >> target [

	^ target
]

{ #category : 'accessing' }
LLVMAOTProfileExporter >> target: aSymbol [

	target := aSymbol
]

{ #category : 'exporting' }
LLVMAOTProfileExporter >> toJSONString [
	"Serialize the profile in exact pharo-vm Pass 3 AOT format_version 1 JSON schema"

	^ String streamContents: [ :s |
		  s
			  nextPutAll: '{'; lf;
			  nextPutAll: '  "format_version": 1,'; lf;
			  nextPutAll: '  "description": '.
		  self writeJSONString: (description ifNil: [ '' ]) on: s.
		  s
			  nextPutAll: ','; lf;
			  nextPutAll: '  "method_count": ';
			  print: entries size;
			  nextPutAll: ','; lf;
			  nextPutAll: '  "methods": ['.
		  entries isEmpty ifFalse: [ s lf ].
		  entries withIndexDo: [ :entry :idx |
			  self writeEntry: entry on: s.
			  idx < entries size ifTrue: [ s nextPut: $, ].
			  s lf ].
		  entries isEmpty
			  ifTrue: [ s nextPutAll: ']'; lf ]
			  ifFalse: [ s nextPutAll: '  ]'; lf ].
		  s nextPutAll: '}'; lf ]
]

{ #category : 'private' }
LLVMAOTProfileExporter >> typeMap: aTypes sortsBefore: bTypes [
	"Sort specializations deterministically: descending arity first, then lexicographically by sorted (paramKey, typeName) pairs where 'self' sorts before numeric argument indices and numeric indices compare numerically (0, 1, 2, ..., 10)."

	| aKeys bKeys |
	aTypes size = bTypes size ifFalse: [ ^ aTypes size > bTypes size ].
	aKeys := self sortedTypeKeysFor: aTypes.
	bKeys := self sortedTypeKeysFor: bTypes.
	1 to: aKeys size do: [ :i |
		| ak bk av bv |
		ak := aKeys at: i.
		bk := bKeys at: i.
		ak = bk ifFalse: [
			ak = 'self' ifTrue: [ ^ true ].
			bk = 'self' ifTrue: [ ^ false ].
			^ ak asInteger < bk asInteger ].
		av := aTypes at: ak.
		bv := bTypes at: bk.
		av = bv ifFalse: [ ^ av < bv ] ].
	^ true
]

{ #category : 'validation' }
LLVMAOTProfileExporter >> validateAndNormalizeProfileEntry: rawEntry ifInvalid: invalidBlock [
	"Validate and normalize a parsed profile JSON method entry against its header_oop and bytecodes (matching the former lower_pass3_aot.py>>validate_profile_entry_schema and the former Python reference). Answer a normalized Dictionary, or the value of invalidBlock with a diagnostic string."

	| rawHeader headerOop rawBC bc expArgs expTemps expLits expBcStart expBcLen expHashInt expHashHex expHeaderHex aotTarget aotUnroll aotVec aotFastMath aotBranchless normSpecs normKsels eligReport norm name rawSources rawAliases |
	rawEntry isDictionary ifFalse: [ ^ invalidBlock value: 'profile entry must be an object' ].

	rawHeader := rawEntry at: 'header_oop' ifAbsent: [
		             ^ invalidBlock value: 'missing header_oop' ].
	headerOop := self parseUint64: rawHeader ifInvalid: [
		             ^ invalidBlock value: 'malformed header_oop: ' , rawHeader printString ].
	(headerOop bitAnd: 7) = 1 ifFalse: [
		^ invalidBlock value: 'header_oop missing Spur64 SmallInteger tag' ].
	(headerOop bitShift: -63) = 1 ifFalse: [
		^ invalidBlock value: 'header_oop signFlag != 1 (not SistaV1)' ].
	(headerOop bitAnd: 16r80000) = 0 ifFalse: [
		^ invalidBlock value: 'header_oop has primitive bit set' ].

	rawBC := rawEntry at: 'bytecodes' ifAbsent: [
		         ^ invalidBlock value: 'missing bytecodes' ].
	(rawBC isCollection and: [ rawBC isSequenceable and: [ rawBC isString not ] ]) ifFalse: [
		^ invalidBlock value: 'bytecodes must be an array' ].
	bc := ByteArray new: rawBC size.
	1 to: rawBC size do: [ :i |
		| b |
		b := rawBC at: i.
		(b isInteger and: [ b >= 0 and: [ b <= 255 ] ]) ifFalse: [
			^ invalidBlock value: 'bytecode value outside 0..255: ' , b printString ].
		bc at: i put: b ].

	expArgs := (headerOop bitShift: -27) bitAnd: 16rF.
	expTemps := (headerOop bitShift: -21) bitAnd: 16r3F.
	expLits := (headerOop bitShift: -3) bitAnd: 16r7FFF.
	expBcStart := (headerOop bitAnd: 16r3FFF8) + 16.
	expBcLen := bc size.
	expHashInt := LLVMAOTEligibility fnv1a64ForHeaderOop: headerOop bytecodes: bc.
	expHashHex := '0x' , (expHashInt printStringBase: 16 length: 16 padded: true) asLowercase.
	expHeaderHex := '0x' , (headerOop printStringBase: 16 length: 16 padded: true) asLowercase.

	{
		('num_args' -> expArgs).
		('num_temps' -> expTemps).
		('num_literals' -> expLits).
		('bc_start' -> expBcStart).
		('bc_len' -> expBcLen) } do: [ :pair |
		(rawEntry includesKey: pair key) ifTrue: [
			| got |
			got := rawEntry at: pair key.
			(got isInteger and: [ got = pair value ]) ifFalse: [
				^ invalidBlock value:
					  pair key , ' mismatch: got ' , got printString , ', expected ' , pair value asString ] ] ].

	(rawEntry includesKey: 'fnv1a_64') ifTrue: [
		| rawHash gotHashInt |
		rawHash := rawEntry at: 'fnv1a_64'.
		gotHashInt := self parseUint64: rawHash ifInvalid: [
			              ^ invalidBlock value: 'invalid fnv1a_64: ' , rawHash printString ].
		gotHashInt = expHashInt ifFalse: [
			^ invalidBlock value:
				  'fnv1a_64 mismatch: got ' , rawHash printString , ', expected ' , expHashHex ] ].

	aotTarget := rawEntry at: 'aot_target' ifAbsent: [ 'all' ].
	(aotTarget isString and: [ #( 'all' 'native' 'wasm' ) includes: aotTarget ]) ifFalse: [
		^ invalidBlock value: 'invalid aot_target: ' , aotTarget printString ].

	aotUnroll := nil.
	(rawEntry includesKey: 'aot_unroll') ifTrue: [
		| rawU |
		rawU := rawEntry at: 'aot_unroll'.
		rawU ifNotNil: [
			(LLVMAOTPragmaPlugin isValidUnrollCount: rawU) ifFalse: [
				^ invalidBlock value: 'invalid aot_unroll value: ' , rawU printString ].
			aotUnroll := rawU ] ].

	aotVec := false.
	(rawEntry includesKey: 'aot_vectorize') ifTrue: [
		| rawV |
		rawV := rawEntry at: 'aot_vectorize'.
		rawV ifNotNil: [
			(rawV isKindOf: Boolean) ifFalse: [
				^ invalidBlock value: 'invalid aot_vectorize (must be bool): ' , rawV printString ].
			aotVec := rawV ] ].

	aotFastMath := false.
	(rawEntry includesKey: 'aot_fast_math') ifTrue: [
		| rawFM |
		rawFM := rawEntry at: 'aot_fast_math'.
		rawFM ifNotNil: [
			(rawFM isKindOf: Boolean) ifFalse: [
				^ invalidBlock value: 'invalid aot_fast_math (must be bool): ' , rawFM printString ].
			aotFastMath := rawFM ] ].

	aotBranchless := false.
	(rawEntry includesKey: 'aot_branchless') ifTrue: [
		| rawBL |
		rawBL := rawEntry at: 'aot_branchless'.
		rawBL ifNotNil: [
			(rawBL isKindOf: Boolean) ifFalse: [
				^ invalidBlock value: 'invalid aot_branchless (must be bool): ' , rawBL printString ].
			aotBranchless := rawBL ] ].

	normSpecs := #(  ).
	(rawEntry includesKey: 'specializations') ifTrue: [
		| rawSpecs |
		rawSpecs := rawEntry at: 'specializations'.
		rawSpecs ifNotNil: [
			| specBySig orderedStates |
			(rawSpecs isCollection and: [ rawSpecs isSequenceable and: [ rawSpecs isString not ] ]) ifFalse: [
				^ invalidBlock value: '''specializations'' must be a list' ].
			specBySig := Dictionary new.
			rawSpecs do: [ :rawSp |
				| sp spTypes sigKey cur |
				sp := self
					      validateSpecializationDict: rawSp
					      numArgs: expArgs
					      ifInvalid: [ :msg | ^ invalidBlock value: msg ].
				spTypes := sp at: 'types'.
				sigKey := self canonicalTypeKeyFor: spTypes.
				cur := specBySig at: sigKey ifAbsent: [ nil ].
				cur
					ifNil: [
						specBySig at: sigKey put: (Dictionary new
								 at: #types put: spTypes;
								 at: #sources put: (sp at: 'sources' ifAbsent: [ #(  ) ]) asSet;
								 at: #unroll put: (sp at: 'unroll' ifAbsent: [ nil ]);
								 at: #unrollConflict put: false;
								 at: #vectorize put: ((sp at: 'vectorize' ifAbsent: [ false ]) == true);
								 at: #fastMath put: ((sp at: 'fastMath' ifAbsent: [ aotFastMath ]) == true);
								 at: #branchless put: ((sp at: 'branchless' ifAbsent: [ false ]) == true);
								 yourself) ]
					ifNotNil: [
						(cur at: #sources) addAll: (sp at: 'sources' ifAbsent: [ #(  ) ]).
						self
							mergeUnroll: (sp at: 'unroll' ifAbsent: [ nil ])
							into: cur
							key: #unroll
							conflictKey: #unrollConflict.
						(sp at: 'vectorize' ifAbsent: [ false ]) == true ifTrue: [
							cur at: #vectorize put: true ].
						cur
							at: #fastMath
							put: ((cur at: #fastMath ifAbsent: [ false ]) and: [
								 (sp at: 'fastMath' ifAbsent: [ aotFastMath ]) == true ]).
						(sp at: 'branchless' ifAbsent: [ false ]) == true ifTrue: [
							cur at: #branchless put: true ] ] ].
			orderedStates := specBySig values asArray sorted: [ :a :b |
				                 self typeMap: (a at: #types) sortsBefore: (b at: #types) ].
			orderedStates size > self class maxSpecializations ifTrue: [
				orderedStates := orderedStates copyFrom: 1 to: self class maxSpecializations ].
			normSpecs := orderedStates collect: [ :st |
				             | srec |
				             srec := Dictionary new.
				             srec at: 'types' put: (st at: #types).
				             ((st at: #unrollConflict) not and: [ (st at: #unroll) notNil ]) ifTrue: [
					             srec at: 'unroll' put: (st at: #unroll) ].
				             (st at: #vectorize) ifTrue: [ srec at: 'vectorize' put: true ].
				             (st at: #fastMath)
					             ifTrue: [ srec at: 'fastMath' put: true ]
					             ifFalse: [ aotFastMath ifTrue: [ srec at: 'fastMath' put: false ] ].
				             (st at: #branchless) ifTrue: [ srec at: 'branchless' put: true ].
				             (st at: #sources) isNotEmpty ifTrue: [
					             srec at: 'sources' put: (st at: #sources) asArray sorted ].
				             srec ] ] ].

	eligReport := LLVMAOTEligibility checkBytecodes: bc.
	eligReport isEligible ifFalse: [
		^ invalidBlock value: ('; ' join: eligReport reasons) ].

	normKsels := nil.
	(rawEntry includesKey: 'known_send_literals') ifTrue: [
		| rawK |
		rawK := rawEntry at: 'known_send_literals'.
		rawK
			ifNil: [
				warnings add:
					'Dropping malformed known_send_literals (null) in ' , (self entryLabelFor: rawEntry) ]
			ifNotNil: [
				normKsels := self class validateKnownSendLiterals: rawK numLiterals: expLits.
				normKsels ifNil: [
					warnings add:
						'Dropping malformed known_send_literals in ' , (self entryLabelFor: rawEntry)
						, ': ' , rawK printString ] ] ].

	name := rawEntry at: 'name' ifAbsent: [ '<unnamed>' ].
	(name isString and: [ name isNotEmpty ]) ifFalse: [ name := '<unnamed>' ].

	norm := Dictionary new
		        at: 'name' put: name;
		        at: 'header_oop' put: expHeaderHex;
		        at: 'num_args' put: expArgs;
		        at: 'num_temps' put: expTemps;
		        at: 'num_literals' put: expLits;
		        at: 'bc_start' put: expBcStart;
		        at: 'bc_len' put: expBcLen;
		        at: 'fnv1a_64' put: expHashHex;
		        at: 'bytecodes' put: bc;
		        yourself.

	rawSources := rawEntry at: 'sources' ifAbsent: [ nil ].
	(rawSources isCollection and: [
		 rawSources isSequenceable and: [
			 rawSources isString not and: [
				 rawSources allSatisfy: [ :s | s isString and: [ s isNotEmpty ] ] ] ] ])
		ifTrue: [ norm at: 'sources' put: rawSources asArray ].

	rawAliases := rawEntry at: 'aliases' ifAbsent: [ nil ].
	(rawAliases isCollection and: [
		 rawAliases isSequenceable and: [
			 rawAliases isString not and: [
				 rawAliases allSatisfy: [ :s | s isString and: [ s isNotEmpty ] ] ] ] ])
		ifTrue: [ norm at: 'aliases' put: rawAliases asArray ].

	aotTarget = 'all' ifFalse: [ norm at: 'aot_target' put: aotTarget ].
	aotUnroll ifNotNil: [ norm at: 'aot_unroll' put: aotUnroll ].
	aotVec ifTrue: [ norm at: 'aot_vectorize' put: true ].
	aotFastMath ifTrue: [ norm at: 'aot_fast_math' put: true ].
	aotBranchless ifTrue: [ norm at: 'aot_branchless' put: true ].
	normSpecs isNotEmpty ifTrue: [ norm at: 'specializations' put: normSpecs ].
	normKsels ifNotNil: [ norm at: 'known_send_literals' put: normKsels ].
	^ norm
]

{ #category : 'private' }
LLVMAOTProfileExporter >> validateRequestedTarget [

	(LLVMAOTPragmaPlugin validTargets includes: target) ifFalse: [
		self error: 'Invalid AOT export target: expected #all, #native, or #wasm, got ' , target printString ]
]

{ #category : 'private' }
LLVMAOTProfileExporter >> validateSpecTypesDict: rawTypes numArgs: numArgs ifInvalid: invalidBlock [

	| allowedStrings normTypes |
	(rawTypes isDictionary and: [ rawTypes isNotEmpty ]) ifFalse: [
		^ invalidBlock value: 'specialization ''types'' must be a non-empty object' ].
	allowedStrings := LLVMAOTPragmaPlugin validTypeNames collect: #asString.
	normTypes := Dictionary new.
	rawTypes keysAndValuesDo: [ :k :v |
		k isString ifFalse: [
			^ invalidBlock value: 'specialization param key must be string, got ' , k printString ].
		k = 'self' ifFalse: [
			(self parseCanonicalArgIndex: k numArgs: numArgs) ifNil: [
				^ invalidBlock value:
					  'invalid specialization param key ' , k printString , ' for num_args=' , numArgs asString ] ].
		(v isString and: [ allowedStrings includes: v ]) ifFalse: [
			^ invalidBlock value:
				  'invalid specialization type ' , v printString , ' for param ' , k printString ].
		normTypes at: k put: v ].
	^ normTypes
]

{ #category : 'private' }
LLVMAOTProfileExporter >> validateSpecializationDict: rawSpec numArgs: numArgs ifInvalid: invalidBlock [

	| allowedKeys normTypes rec |
	rawSpec isDictionary ifFalse: [
		^ invalidBlock value: 'specialization entry must be an object' ].
	allowedKeys := #( 'types' 'unroll' 'vectorize' 'fastMath' 'branchless' 'sources' ).
	rawSpec keysDo: [ :k |
		(allowedKeys includes: k) ifFalse: [
			^ invalidBlock value: 'unknown specialization key: ' , k printString ] ].
	(rawSpec includesKey: 'types') ifFalse: [
		^ invalidBlock value: 'specialization missing required ''types''' ].
	normTypes := self
		             validateSpecTypesDict: (rawSpec at: 'types')
		             numArgs: numArgs
		             ifInvalid: [ :msg | ^ invalidBlock value: msg ].
	rec := Dictionary new
		       at: 'types' put: normTypes;
		       yourself.
	(rawSpec includesKey: 'unroll') ifTrue: [
		| u |
		u := rawSpec at: 'unroll'.
		u ifNotNil: [
			(LLVMAOTPragmaPlugin isValidUnrollCount: u) ifFalse: [
				^ invalidBlock value: 'invalid specialization unroll value: ' , u printString ].
			rec at: 'unroll' put: u ] ].
	(rawSpec includesKey: 'vectorize') ifTrue: [
		| v |
		v := rawSpec at: 'vectorize'.
		v ifNotNil: [
			(v isKindOf: Boolean) ifFalse: [
				^ invalidBlock value: 'invalid specialization vectorize flag (must be bool): ' , v printString ].
			v ifTrue: [ rec at: 'vectorize' put: true ] ] ].
	(rawSpec includesKey: 'fastMath') ifTrue: [
		| fm |
		fm := rawSpec at: 'fastMath'.
		fm ifNotNil: [
			(fm isKindOf: Boolean) ifFalse: [
				^ invalidBlock value: 'invalid specialization fastMath flag (must be bool): ' , fm printString ].
			rec at: 'fastMath' put: fm ] ].
	(rawSpec includesKey: 'branchless') ifTrue: [
		| bl |
		bl := rawSpec at: 'branchless'.
		bl ifNotNil: [
			(bl isKindOf: Boolean) ifFalse: [
				^ invalidBlock value: 'invalid specialization branchless flag (must be bool): ' , bl printString ].
			bl ifTrue: [ rec at: 'branchless' put: true ] ] ].
	(rawSpec includesKey: 'sources') ifTrue: [
		| srcs |
		srcs := rawSpec at: 'sources'.
		srcs ifNotNil: [
			(srcs isCollection and: [
				 srcs isSequenceable and: [
					 srcs isString not and: [
						 srcs allSatisfy: [ :s | s isString and: [ s isNotEmpty ] ] ] ] ])
				ifFalse: [
					^ invalidBlock value: 'specialization ''sources'' must be a list of non-empty strings' ].
			rec at: 'sources' put: srcs asSet asArray sorted ] ].
	^ rec
]

{ #category : 'accessing' }
LLVMAOTProfileExporter >> warnings [

	^ warnings copy
]

{ #category : 'private' }
LLVMAOTProfileExporter >> writeEntry: entry on: s [

	| bytecodes sources aliases |
	s nextPutAll: '    {'; lf.
	s nextPutAll: '      "name": '.
	self writeJSONString: (entry at: 'name') on: s.
	s nextPutAll: ','; lf.
	s nextPutAll: '      "header_oop": '.
	self writeJSONString: (entry at: 'header_oop') on: s.
	s nextPutAll: ','; lf.
	s nextPutAll: '      "num_args": '; print: (entry at: 'num_args'); nextPutAll: ','; lf.
	s nextPutAll: '      "num_temps": '; print: (entry at: 'num_temps'); nextPutAll: ','; lf.
	s nextPutAll: '      "num_literals": '; print: (entry at: 'num_literals'); nextPutAll: ','; lf.
	s nextPutAll: '      "bc_start": '; print: (entry at: 'bc_start'); nextPutAll: ','; lf.
	s nextPutAll: '      "bc_len": '; print: (entry at: 'bc_len'); nextPutAll: ','; lf.
	s nextPutAll: '      "fnv1a_64": '.
	self writeJSONString: (entry at: 'fnv1a_64') on: s.
	s nextPutAll: ','; lf.
	s nextPutAll: '      "bytecodes": ['; lf.
	bytecodes := entry at: 'bytecodes'.
	bytecodes withIndexDo: [ :b :i |
		s nextPutAll: '        '; print: b.
		i < bytecodes size ifTrue: [ s nextPut: $, ].
		s lf ].
	s nextPutAll: '      ],'; lf.
	s nextPutAll: '      "sources": ['; lf.
	sources := entry at: 'sources'.
	sources withIndexDo: [ :src :i |
		s nextPutAll: '        '.
		self writeJSONString: src on: s.
		i < sources size ifTrue: [ s nextPut: $, ].
		s lf ].
	s nextPutAll: '      ],'; lf.
	s nextPutAll: '      "aliases": ['; lf.
	aliases := entry at: 'aliases'.
	aliases withIndexDo: [ :al :i |
		s nextPutAll: '        '.
		self writeJSONString: al on: s.
		i < aliases size ifTrue: [ s nextPut: $, ].
		s lf ].
	s nextPutAll: '      ],'; lf.
	(entry includesKey: 'aot_target') ifTrue: [
		s nextPutAll: '      "aot_target": '.
		self writeJSONString: (entry at: 'aot_target') on: s.
		s nextPutAll: ','; lf ].
	(entry includesKey: 'aot_unroll') ifTrue: [
		s nextPutAll: '      "aot_unroll": '.
		self writeJSONValue: (entry at: 'aot_unroll') indent: 6 on: s.
		s nextPutAll: ','; lf ].
	(entry includesKey: 'aot_vectorize') ifTrue: [
		s nextPutAll: '      "aot_vectorize": '.
		self writeJSONValue: (entry at: 'aot_vectorize') indent: 6 on: s.
		s nextPutAll: ','; lf ].
	(entry includesKey: 'aot_fast_math') ifTrue: [
		s nextPutAll: '      "aot_fast_math": '.
		self writeJSONValue: (entry at: 'aot_fast_math') indent: 6 on: s.
		s nextPutAll: ','; lf ].
	(entry includesKey: 'aot_branchless') ifTrue: [
		s nextPutAll: '      "aot_branchless": '.
		self writeJSONValue: (entry at: 'aot_branchless') indent: 6 on: s.
		s nextPutAll: ','; lf ].
	(entry includesKey: 'specializations') ifTrue: [
		s nextPutAll: '      "specializations": '.
		self writeSpecializations: (entry at: 'specializations') indent: 6 on: s.
		s nextPutAll: ','; lf ].
	(entry includesKey: 'known_send_literals') ifTrue: [
		s nextPutAll: '      "known_send_literals": '.
		self writeJSONValue: (entry at: 'known_send_literals') indent: 6 on: s.
		s nextPutAll: ','; lf ].
	s nextPutAll: '      "id": '.
	self writeJSONString: (entry at: 'id') on: s.
	s lf.
	s nextPutAll: '    }'
]

{ #category : 'private' }
LLVMAOTProfileExporter >> writeJSONString: aString on: aStream [

	aStream nextPut: $".
	aString do: [ :ch |
		| cp |
		cp := ch codePoint.
		ch = $"
			ifTrue: [ aStream nextPutAll: '\"' ]
			ifFalse: [
				ch = $\
					ifTrue: [ aStream nextPutAll: '\\' ]
					ifFalse: [
						cp = 10
							ifTrue: [ aStream nextPutAll: '\n' ]
							ifFalse: [
								cp = 13
									ifTrue: [ aStream nextPutAll: '\r' ]
									ifFalse: [
										cp = 9
											ifTrue: [ aStream nextPutAll: '\t' ]
											ifFalse: [
												cp < 32
													ifTrue: [
														aStream
															nextPutAll: '\u';
															nextPutAll: (cp printStringBase: 16 length: 4 padded: true) asLowercase ]
													ifFalse: [ aStream nextPut: ch ] ] ] ] ] ] ].
	aStream nextPut: $"
]

{ #category : 'private' }
LLVMAOTProfileExporter >> writeJSONValue: aValue indent: indentLevel on: aStream [

	aValue ifNil: [
		aStream nextPutAll: 'null'.
		^ self ].
	aValue == true ifTrue: [
		aStream nextPutAll: 'true'.
		^ self ].
	aValue == false ifTrue: [
		aStream nextPutAll: 'false'.
		^ self ].
	aValue isInteger ifTrue: [
		aStream print: aValue.
		^ self ].
	aValue isString ifTrue: [
		self writeJSONString: aValue on: aStream.
		^ self ].
	aValue isDictionary ifTrue: [
		| keys outerPad innerPad |
		keys := aValue keys asArray sorted: [ :a :b | a asString <= b asString ].
		keys isEmpty ifTrue: [
			aStream nextPutAll: '{}'.
			^ self ].
		outerPad := String new: indentLevel withAll: Character space.
		innerPad := String new: indentLevel + 2 withAll: Character space.
		aStream nextPut: ${; lf.
		keys withIndexDo: [ :k :i |
			aStream nextPutAll: innerPad.
			self writeJSONString: k asString on: aStream.
			aStream nextPutAll: ': '.
			self writeJSONValue: (aValue at: k) indent: indentLevel + 2 on: aStream.
			i < keys size ifTrue: [ aStream nextPut: $, ].
			aStream lf ].
		aStream nextPutAll: outerPad; nextPut: $}.
		^ self ].
	(aValue isCollection and: [ aValue isSequenceable ]) ifTrue: [
		| outerPad innerPad |
		aValue isEmpty ifTrue: [
			aStream nextPutAll: '[]'.
			^ self ].
		outerPad := String new: indentLevel withAll: Character space.
		innerPad := String new: indentLevel + 2 withAll: Character space.
		aStream nextPut: $[; lf.
		aValue withIndexDo: [ :el :i |
			aStream nextPutAll: innerPad.
			self writeJSONValue: el indent: indentLevel + 2 on: aStream.
			i < aValue size ifTrue: [ aStream nextPut: $, ].
			aStream lf ].
		aStream nextPutAll: outerPad; nextPut: $].
		^ self ].
	self error: 'Unsupported JSON value: ' , aValue printString
]

{ #category : 'private' }
LLVMAOTProfileExporter >> writeSpecialization: spec indent: indentLevel on: aStream [

	| outerPad innerPad fieldKeys |
	outerPad := String new: indentLevel withAll: Character space.
	innerPad := String new: indentLevel + 2 withAll: Character space.
	fieldKeys := OrderedCollection with: 'types'.
	(spec includesKey: 'unroll') ifTrue: [ fieldKeys add: 'unroll' ].
	(spec includesKey: 'vectorize') ifTrue: [ fieldKeys add: 'vectorize' ].
	(spec includesKey: 'fastMath') ifTrue: [ fieldKeys add: 'fastMath' ].
	(spec includesKey: 'branchless') ifTrue: [ fieldKeys add: 'branchless' ].
	(spec includesKey: 'sources') ifTrue: [ fieldKeys add: 'sources' ].
	aStream nextPut: ${; lf.
	fieldKeys withIndexDo: [ :fk :i |
		aStream nextPutAll: innerPad.
		self writeJSONString: fk on: aStream.
		aStream nextPutAll: ': '.
		fk = 'types'
			ifTrue: [ self writeTypeMap: (spec at: 'types') indent: indentLevel + 2 on: aStream ]
			ifFalse: [ self writeJSONValue: (spec at: fk) indent: indentLevel + 2 on: aStream ].
		i < fieldKeys size ifTrue: [ aStream nextPut: $, ].
		aStream lf ].
	aStream nextPutAll: outerPad; nextPut: $}
]

{ #category : 'private' }
LLVMAOTProfileExporter >> writeSpecializations: specs indent: indentLevel on: aStream [

	| outerPad innerPad |
	specs isEmpty ifTrue: [
		aStream nextPutAll: '[]'.
		^ self ].
	outerPad := String new: indentLevel withAll: Character space.
	innerPad := String new: indentLevel + 2 withAll: Character space.
	aStream nextPut: $[; lf.
	specs withIndexDo: [ :spec :i |
		aStream nextPutAll: innerPad.
		self writeSpecialization: spec indent: indentLevel + 2 on: aStream.
		i < specs size ifTrue: [ aStream nextPut: $, ].
		aStream lf ].
	aStream nextPutAll: outerPad; nextPut: $]
]

{ #category : 'private' }
LLVMAOTProfileExporter >> writeTypeMap: aTypeDict indent: indentLevel on: aStream [

	| keys innerPad outerPad |
	keys := self sortedTypeKeysFor: aTypeDict.
	keys isEmpty ifTrue: [
		aStream nextPutAll: '{}'.
		^ self ].
	outerPad := String new: indentLevel withAll: Character space.
	innerPad := String new: indentLevel + 2 withAll: Character space.
	aStream nextPut: ${; lf.
	keys withIndexDo: [ :k :i |
		aStream nextPutAll: innerPad.
		self writeJSONString: k on: aStream.
		aStream nextPutAll: ': '.
		self writeJSONString: (aTypeDict at: k) on: aStream.
		i < keys size ifTrue: [ aStream nextPut: $, ].
		aStream lf ].
	aStream nextPutAll: outerPad; nextPut: $}
]

{ #category : 'exporting' }
LLVMAOTProfileExporter >> writeToFileNamed: aFilePath [
	"Write JSON atomically via a sibling temp file so partial writes never corrupt aFilePath"

	| ref tmpRef moved |
	ref := aFilePath asFileReference.
	ref parent ensureCreateDirectory.
	tmpRef := ref parent / ('.' , ref basename , '.tmp_' , 1000000 atRandom asString).
	moved := false.
	[
		tmpRef ensureDelete.
		tmpRef writeStreamDo: [ :s | s nextPutAll: self toJSONString ].
		ref ensureDelete.
		tmpRef moveTo: ref.
		moved := true ]
		ensure: [ moved ifFalse: [ tmpRef ensureDelete ] ].
	^ ref
]
