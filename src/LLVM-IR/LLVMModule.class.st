"
I represent an LLVM IR compilation unit (module) holding target metadata, external function/global declarations, `LLVMFunction` definitions, and named/numbered metadata nodes (`!llvmir.aot.entries`).

Call `#printIR` to serialize me deterministically to textual LLVM IR (`.ll`) via `LLVMIRPrinter`.
"
Class {
	#name : 'LLVMModule',
	#superclass : 'Object',
	#instVars : [
		'name',
		'context',
		'targetDataLayout',
		'targetTriple',
		'declarations',
		'declaredNames',
		'globals',
		'globalNames',
		'functions',
		'namedMetadata'
	],
	#category : 'LLVM-IR',
	#package : 'LLVM-IR'
}

{ #category : 'instance creation' }
LLVMModule class >> named: aNameString [

	^ self new
		  name: aNameString;
		  yourself
]

{ #category : 'metadata' }
LLVMModule >> addAotEntryNamed: fnNameString headerOopHex: headerHexString fnv1a64Hex: hashHexString bcLen: bcLenInteger [
	"Emit the exact `!llvmir.aot.entries` module metadata contract expected by LLVMOrcPlugin."

	| nodeContent nodeId existing |
	nodeContent := String streamContents: [ :s |
		               s
			               nextPutAll: '!{!"';
			               nextPutAll: (LLVMIRPrinter escapeIRString: fnNameString);
			               nextPutAll: '", !"';
			               nextPutAll: (LLVMIRPrinter escapeIRString: headerHexString);
			               nextPutAll: '", !"';
			               nextPutAll: (LLVMIRPrinter escapeIRString: hashHexString);
			               nextPutAll: '", i32 ';
			               print: bcLenInteger;
			               nextPut: $} ].
	nodeId := self addMetadataNode: nodeContent.
	existing := namedMetadata
		            detect: [ :assoc | assoc key = 'llvmir.aot.entries' ]
		            ifNone: [ nil ].
	existing
		ifNil: [
			namedMetadata add:
				'llvmir.aot.entries' -> (OrderedCollection with: nodeId) ]
		ifNotNil: [ existing value add: nodeId ].
	^ nodeId
]

{ #category : 'metadata' }
LLVMModule >> addBranchWeightsLikely: trueWeight unlikely: falseWeight [
	"Register a `!{!""branch_weights"", i32 trueWeight, i32 falseWeight}` metadata node and return its 0-based id."

	^ self addMetadataNode: (String streamContents: [ :s |
		   s
			   nextPutAll: '!{!"branch_weights", i32 ';
			   print: trueWeight;
			   nextPutAll: ', i32 ';
			   print: falseWeight;
			   nextPut: $} ])
]

{ #category : 'metadata' }
LLVMModule >> addLoopMetadataUnroll: unrollCountOrNil vectorize: vectorizeBool [
	"Register an LLVM 23 distinct self-referencing loop metadata node `!N = distinct !{!N, ...}` and return N."

	| childIds |
	childIds := OrderedCollection new.
	unrollCountOrNil ifNotNil: [ :k |
		k > 0 ifTrue: [
			childIds add: (self addMetadataNode:
				 '!{!"llvm.loop.unroll.count", i32 ' , k asString , '}') ] ].
	vectorizeBool == true ifTrue: [
		childIds add: (self addMetadataNode:
			 '!{!"llvm.loop.vectorize.enable", i1 true}') ].
	^ context addMetadataNodeWithIdBlock: [ :loopId |
		  String streamContents: [ :s |
			  s
				  nextPutAll: 'distinct !{!';
				  print: loopId.
			  childIds do: [ :cid |
				  s
					  nextPutAll: ', !';
					  print: cid ].
			  s nextPut: $} ] ]
]

{ #category : 'metadata' }
LLVMModule >> addMetadataNode: aContentString [

	^ context addMetadataNode: aContentString
]

{ #category : 'metadata' }
LLVMModule >> addNamedMetadata: aNameString nodeIds: anIntegerCollection [

	| existing |
	existing := namedMetadata
		            detect: [ :assoc | assoc key = aNameString ]
		            ifNone: [ nil ].
	existing
		ifNil: [
			namedMetadata add: aNameString -> anIntegerCollection asOrderedCollection ]
		ifNotNil: [ existing value addAll: anIntegerCollection ].
	^ existing
]

{ #category : 'accessing' }
LLVMModule >> context [

	^ context
]

{ #category : 'declarations' }
LLVMModule >> declareExternalGlobal: aNameString type: anLLVMType align: alignInteger [

	| declLine |
	(globalNames includes: aNameString) ifTrue: [
		^ LLVMValue global: aNameString type: LLVMType ptr ].
	globalNames add: aNameString.
	declLine := String streamContents: [ :s |
		            s
			            nextPut: $@;
			            nextPutAll: (LLVMIRPrinter formatIdentifier: aNameString);
			            nextPutAll: ' = external global ';
			            nextPutAll: anLLVMType irString.
		            alignInteger ifNotNil: [
			            s
				            nextPutAll: ', align ';
				            print: alignInteger ] ].
	globals add: declLine.
	^ LLVMValue global: aNameString type: LLVMType ptr
]

{ #category : 'declarations' }
LLVMModule >> declareFunction: aNameString returnType: aReturnType paramTypes: aParamTypesArray [

	^ self
		  declareFunction: aNameString
		  returnType: aReturnType
		  paramTypes: aParamTypesArray
		  attributes: nil
]

{ #category : 'declarations' }
LLVMModule >> declareFunction: aNameString returnType: aReturnType paramTypes: aParamTypesArray attributes: attrStringOrNil [

	| declLine |
	((declaredNames includes: aNameString) or: [
		 functions anySatisfy: [ :f | f name = aNameString ] ]) ifTrue: [
		^ LLVMValue global: aNameString type: LLVMType ptr ].
	declaredNames add: aNameString.
	declLine := String streamContents: [ :s |
		            s
			            nextPutAll: 'declare ';
			            nextPutAll: aReturnType irString;
			            nextPutAll: ' @';
			            nextPutAll: (LLVMIRPrinter formatIdentifier: aNameString);
			            nextPut: $(.
		            aParamTypesArray withIndexDo: [ :pt :i |
			            i > 1 ifTrue: [ s nextPutAll: ', ' ].
			            s nextPutAll: pt irString ].
		            s nextPut: $).
		            (attrStringOrNil notNil and: [ attrStringOrNil isNotEmpty ]) ifTrue: [
			            s
				            space;
				            nextPutAll: attrStringOrNil ] ].
	declarations add: declLine.
	^ LLVMValue global: aNameString type: LLVMType ptr
]

{ #category : 'accessing' }
LLVMModule >> declarations [

	^ declarations copy
]

{ #category : 'functions' }
LLVMModule >> defineFunction: aNameString returnType: aReturnType paramTypes: aParamTypesArray paramNames: aParamNamesArray [

	^ self
		  defineFunction: aNameString
		  returnType: aReturnType
		  paramTypes: aParamTypesArray
		  paramNames: aParamNamesArray
		  attributes: 'nounwind'
]

{ #category : 'functions' }
LLVMModule >> defineFunction: aNameString returnType: aReturnType paramTypes: aParamTypesArray paramNames: aParamNamesArray attributes: attrStringOrNil [

	| fn |
	fn := LLVMFunction
		      named: aNameString
		      returnType: aReturnType
		      paramTypes: aParamTypesArray
		      paramNames: aParamNamesArray
		      in: self.
	fn attributes: attrStringOrNil.
	functions add: fn.
	^ fn
]

{ #category : 'accessing' }
LLVMModule >> functions [

	^ functions copy
]

{ #category : 'accessing' }
LLVMModule >> globals [

	^ globals copy
]

{ #category : 'initialization' }
LLVMModule >> initialize [

	super initialize.
	name := 'module'.
	context := LLVMContext new.
	declarations := OrderedCollection new.
	declaredNames := Set new.
	globals := OrderedCollection new.
	globalNames := Set new.
	functions := OrderedCollection new.
	namedMetadata := OrderedCollection new
]

{ #category : 'accessing' }
LLVMModule >> metadataNodes [

	^ context metadataNodes
]

{ #category : 'accessing' }
LLVMModule >> name [

	^ name
]

{ #category : 'accessing' }
LLVMModule >> name: aString [

	name := aString
]

{ #category : 'accessing' }
LLVMModule >> namedMetadata [

	^ namedMetadata copy
]

{ #category : 'printing' }
LLVMModule >> printIR [

	^ LLVMIRPrinter printModule: self
]

{ #category : 'printing' }
LLVMModule >> printOn: aStream [

	super printOn: aStream.
	aStream
		nextPut: $(;
		nextPutAll: name;
		nextPutAll: ', ';
		print: functions size;
		nextPutAll: ' fn)';
		yourself
]

{ #category : 'accessing' }
LLVMModule >> targetDataLayout [

	^ targetDataLayout
]

{ #category : 'accessing' }
LLVMModule >> targetDataLayout: aStringOrNil [

	targetDataLayout := aStringOrNil
]

{ #category : 'accessing' }
LLVMModule >> targetTriple [

	^ targetTriple
]

{ #category : 'accessing' }
LLVMModule >> targetTriple: aStringOrNil [

	targetTriple := aStringOrNil
]
