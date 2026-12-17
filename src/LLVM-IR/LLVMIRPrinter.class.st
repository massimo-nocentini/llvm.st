"
I serialize an `LLVMModule` deterministically into textual LLVM IR (`.ll`) with Unix line endings (`LF`).
"
Class {
	#name : 'LLVMIRPrinter',
	#superclass : 'Object',
	#category : 'LLVM-IR',
	#package : 'LLVM-IR'
}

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
	aStream
		nextPutAll: anLLVMFunction returnType irString;
		nextPutAll: ' @';
		nextPutAll: anLLVMFunction name;
		nextPut: $(.
	anLLVMFunction arguments withIndexDo: [ :arg :i |
		i > 1 ifTrue: [ aStream nextPutAll: ', ' ].
		aStream nextPutAll: arg typedOperand ].
	aStream nextPut: $).
	(anLLVMFunction attributes notNil and: [ anLLVMFunction attributes isNotEmpty ]) ifTrue: [
		aStream
			space;
			nextPutAll: anLLVMFunction attributes ].
	aStream
		nextPutAll: ' {';
		lf.
	anLLVMFunction blocks do: [ :bb |
		aStream
			nextPutAll: bb name;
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
			  nextPutAll: anLLVMModule name;
			  nextPut: $';
			  lf.
		  anLLVMModule targetDataLayout ifNotNil: [ :dl |
			  s
				  nextPutAll: 'target datalayout = "';
				  nextPutAll: dl;
				  nextPut: $";
				  lf ].
		  anLLVMModule targetTriple ifNotNil: [ :tr |
			  s
				  nextPutAll: 'target triple = "';
				  nextPutAll: tr;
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
					  nextPutAll: assoc key;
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
