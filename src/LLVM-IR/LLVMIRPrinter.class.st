"
I serialize an `LLVMModule` deterministically into textual LLVM IR (`.ll`) with Unix line endings (`LF`).
"
Class {
	#name : 'LLVMIRPrinter',
	#superclass : 'Object',
	#category : 'LLVM-IR',
	#package : 'LLVM-IR'
}

{ #category : 'escaping' }
LLVMIRPrinter class >> escapeBytesOf: aString keepingByteBlock: aBlock [

	| hexDigits bytes |
	aString ifNil: [ ^ '' ].
	hexDigits := '0123456789ABCDEF'.
	bytes := aString asString utf8Encoded.
	^ String streamContents: [ :s |
		  bytes withIndexDo: [ :b :i |
			  (aBlock value: b value: i)
				  ifTrue: [ s nextPut: (Character value: b) ]
				  ifFalse: [
					  s
						  nextPut: $\;
						  nextPut: (hexDigits at: (b bitShift: -4) + 1);
						  nextPut: (hexDigits at: (b bitAnd: 16r0F) + 1) ] ] ]
]

{ #category : 'escaping' }
LLVMIRPrinter class >> escapeIRString: aString [
	"Escape bytes inside textual LLVM IR double-quoted strings (`""...""` and `!""...""`) using two-digit `\XX` escapes."

	^ self
		  escapeBytesOf: aString
		  keepingByteBlock: [ :b :i |
			  b >= 32 and: [ b <= 126 and: [ b ~= 34 and: [ b ~= 92 ] ] ] ]
]

{ #category : 'escaping' }
LLVMIRPrinter class >> formatCommentText: aString [
	"Keep comment header text single-line and free of unescaped quotes/backslashes/control characters."

	^ self
		  escapeBytesOf: aString
		  keepingByteBlock: [ :b :i |
			  b >= 32 and: [ b <= 126 and: [ b ~= 39 and: [ b ~= 92 ] ] ] ]
]

{ #category : 'escaping' }
LLVMIRPrinter class >> formatIdentifier: aNameString [

	(self isSimpleIdentifier: aNameString) ifTrue: [ ^ aNameString ].
	^ '"' , (self escapeIRString: aNameString) , '"'
]

{ #category : 'escaping' }
LLVMIRPrinter class >> formatNamedMetadataKey: aNameString [

	(self isSimpleIdentifier: aNameString) ifTrue: [ ^ aNameString ].
	(aNameString isNil or: [ aNameString isEmpty ]) ifTrue: [ ^ '_' ].
	^ self
		  escapeBytesOf: aNameString
		  keepingByteBlock: [ :b :i |
			  (self isValidIdentifierHeadByte: b) or: [
				  i > 1 and: [ self isValidIdentifierBodyByte: b ] ] ]
]

{ #category : 'escaping' }
LLVMIRPrinter class >> isSimpleIdentifier: aString [

	| bytes |
	(aString isNil or: [ aString isEmpty ]) ifTrue: [ ^ false ].
	bytes := aString asString utf8Encoded.
	(self isValidIdentifierHeadByte: bytes first) ifFalse: [ ^ false ].
	^ bytes allSatisfy: [ :b | self isValidIdentifierBodyByte: b ]
]

{ #category : 'escaping' }
LLVMIRPrinter class >> isValidIdentifierBodyByte: b [

	^ (self isValidIdentifierHeadByte: b)
		  or: [ (b between: 48 and: 57) or: [ b == 45 ] ]
]

{ #category : 'escaping' }
LLVMIRPrinter class >> isValidIdentifierHeadByte: b [

	^ (b between: 97 and: 122)
		  or: [ (b between: 65 and: 90)
		  or: [ b == 36 or: [ b == 46 or: [ b == 95 ] ] ] ]
]

{ #category : 'printing' }
LLVMIRPrinter class >> printModule: anLLVMModule [

	^ self new printModule: anLLVMModule
]

{ #category : 'printing' }
LLVMIRPrinter >> printFunction: anLLVMFunction on: aStream [

	aStream nextPutAll: 'define '.
	(anLLVMFunction linkage notNil and: [ anLLVMFunction linkage isNotEmpty ]) ifTrue: [
		aStream
			nextPutAll: anLLVMFunction linkage;
			space ].
	(anLLVMFunction callingConv notNil and: [ anLLVMFunction callingConv isNotEmpty ]) ifTrue: [
		aStream
			nextPutAll: anLLVMFunction callingConv;
			space ].
	aStream
		nextPutAll: anLLVMFunction returnType irString;
		nextPutAll: ' @';
		nextPutAll: (self class formatIdentifier: anLLVMFunction name);
		nextPut: $(.
	anLLVMFunction arguments withIndexDo: [ :arg :i |
		i > 1 ifTrue: [ aStream nextPutAll: ', ' ].
		aStream nextPutAll: arg typedParameterOperand ].
	aStream nextPut: $).
	(anLLVMFunction attributes notNil and: [ anLLVMFunction attributes isNotEmpty ]) ifTrue: [
		aStream
			space;
			nextPutAll: anLLVMFunction attributes ].
	anLLVMFunction debugSubprogramId ifNotNil: [ :dbgId |
		aStream
			nextPutAll: ' !dbg !';
			print: dbgId ].
	aStream
		nextPutAll: ' {';
		lf.
	anLLVMFunction blocks do: [ :bb |
		aStream
			nextPutAll: (self class formatIdentifier: bb name);
			nextPut: $:;
			lf.
		bb instructions do: [ :ins |
			aStream
				nextPutAll: '  ';
				nextPutAll: ins;
				lf ] ].
	aStream
		nextPut: $};
		lf
]

{ #category : 'printing' }
LLVMIRPrinter >> printModule: anLLVMModule [

	^ String streamContents: [ :s |
		  s
			  nextPutAll: '; ModuleID = ''';
			  nextPutAll: (self class formatCommentText: anLLVMModule name);
			  nextPut: $';
			  lf.
		  anLLVMModule targetDataLayout ifNotNil: [ :dl |
			  s
				  nextPutAll: 'target datalayout = "';
				  nextPutAll: (self class escapeIRString: dl);
				  nextPut: $";
				  lf ].
		  anLLVMModule targetTriple ifNotNil: [ :tr |
			  s
				  nextPutAll: 'target triple = "';
				  nextPutAll: (self class escapeIRString: tr);
				  nextPut: $";
				  lf ].
		  (anLLVMModule targetDataLayout notNil or: [ anLLVMModule targetTriple notNil ]) ifTrue: [
			  s lf ].
		  anLLVMModule globals isNotEmpty ifTrue: [
			  anLLVMModule globals do: [ :g |
				  s
					  nextPutAll: g;
					  lf ].
			  s lf ].
		  anLLVMModule declarations isNotEmpty ifTrue: [
			  anLLVMModule declarations do: [ :d |
				  s
					  nextPutAll: d;
					  lf ].
			  s lf ].
		  anLLVMModule functions withIndexDo: [ :fn :i |
			  i > 1 ifTrue: [ s lf ].
			  self printFunction: fn on: s ].
		  (anLLVMModule namedMetadata isNotEmpty or: [ anLLVMModule metadataNodes isNotEmpty ]) ifTrue: [
			  s lf.
			  anLLVMModule namedMetadata do: [ :assoc |
				  s
					  nextPut: $!;
					  nextPutAll: (self class formatNamedMetadataKey: assoc key);
					  nextPutAll: ' = !{'.
				  assoc value withIndexDo: [ :nodeId :i |
					  i > 1 ifTrue: [ s nextPutAll: ', ' ].
					  s
						  nextPut: $!;
						  print: nodeId ].
				  s
					  nextPut: $};
					  lf ].
			  anLLVMModule metadataNodes withIndexDo: [ :content :i |
				  s
					  nextPut: $!;
					  print: i - 1;
					  nextPutAll: ' = ';
					  nextPutAll: content;
					  lf ] ] ]
]
