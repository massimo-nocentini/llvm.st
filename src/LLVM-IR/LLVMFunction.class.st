"
I represent an LLVM IR function definition inside an `LLVMModule`, holding its signature, parameter `LLVMValue`s, function attributes, and ordered `LLVMBasicBlock` list.
"
Class {
	#name : 'LLVMFunction',
	#superclass : 'Object',
	#instVars : [
		'module',
		'context',
		'name',
		'linkage',
		'callingConv',
		'returnType',
		'paramTypes',
		'paramNames',
		'attributes',
		'debugSubprogramId',
		'coroutinePrototype',
		'arguments',
		'blocks'
	],
	#category : 'LLVM-IR',
	#package : 'LLVM-IR'
}

{ #category : 'instance creation' }
LLVMFunction class >> named: aName returnType: aRetType paramTypes: aParamTypes paramNames: aParamNames in: anLLVMModule [

	^ self new
		  initializeNamed: aName
		  returnType: aRetType
		  paramTypes: aParamTypes
		  paramNames: aParamNames
		  in: anLLVMModule;
		  yourself
]

{ #category : 'accessing' }
LLVMFunction >> addAttribute: aString [

	(self hasAttribute: aString) ifTrue: [ ^ self ].
	attributes := attributes isEmptyOrNil
		              ifTrue: [ aString ]
		              ifFalse: [ attributes , ' ' , aString ]
]

{ #category : 'blocks' }
LLVMFunction >> appendBlock: aLabelString [

	| uniqueName bb |
	uniqueName := context uniqueLabel: aLabelString.
	bb := LLVMBasicBlock named: uniqueName in: self.
	blocks add: bb.
	^ bb
]

{ #category : 'accessing' }
LLVMFunction >> argumentAt: oneBasedIndex [

	^ arguments at: oneBasedIndex
]

{ #category : 'accessing' }
LLVMFunction >> argumentNamed: aNameString [

	^ arguments detect: [ :arg | arg name = aNameString ]
]

{ #category : 'accessing' }
LLVMFunction >> arguments [

	^ arguments
]

{ #category : 'accessing' }
LLVMFunction >> attributes [

	^ attributes
]

{ #category : 'accessing' }
LLVMFunction >> attributes: anAttributesString [

	attributes := anAttributesString
]

{ #category : 'blocks' }
LLVMFunction >> baseDefinitionOf: aValue [
	"The instruction that defines the pointer from which aValue was made with any number of getelementptr, or an empty string
	when that is no instruction. Without a getelementptr it is definitionOf:."

	| definition index |
	definition := self definitionOf: aValue.
	[
	index := (definition beginsWith: 'getelementptr ')
		         ifTrue: [ definition findString: ', ptr %' ]
		         ifFalse: [ 0 ].
	index > 0 ] whileTrue: [
		definition := self definitionOfOperand: ((definition allButFirst: index + 5) copyUpTo: $,) ].
	^ definition
]

{ #category : 'accessing' }
LLVMFunction >> blocks [

	^ blocks
]

{ #category : 'accessing' }
LLVMFunction >> callingConv [

	^ callingConv
]

{ #category : 'accessing' }
LLVMFunction >> callingConv: aCallingConvStringOrNil [

	callingConv := aCallingConvStringOrNil
]

{ #category : 'accessing' }
LLVMFunction >> context [

	^ context
]

{ #category : 'accessing' }
LLVMFunction >> coroutinePrototype [
	"The type of the continuation functions of a returned-continuation coroutine, or nil."

	^ coroutinePrototype
]

{ #category : 'accessing' }
LLVMFunction >> coroutinePrototype: anLLVMTypeOrNil [

	coroutinePrototype := anLLVMTypeOrNil
]

{ #category : 'accessing' }
LLVMFunction >> debugSubprogramId [

	^ debugSubprogramId
]

{ #category : 'accessing' }
LLVMFunction >> debugSubprogramId: anIntegerOrNil [

	debugSubprogramId := anIntegerOrNil
]

{ #category : 'blocks' }
LLVMFunction >> definitionOf: aValue [
	"The instruction that defines aValue, without the name and the equals sign, or an empty string."

	^ self definitionOfOperand: aValue irOperand
]

{ #category : 'blocks' }
LLVMFunction >> definitionOfOperand: aString [
	"As definitionOf:, for the text of a value, such as '%x'."

	| prefix |
	prefix := aString , ' = '.
	blocks do: [ :block |
		block instructions do: [ :each | (each beginsWith: prefix) ifTrue: [ ^ each allButFirst: prefix size ] ] ].
	^ ''
]

{ #category : 'accessing' }
LLVMFunction >> functionType [

	^ LLVMType functionReturning: returnType params: paramTypes
]

{ #category : 'testing' }
LLVMFunction >> hasAttribute: aString [

	^ attributes isNotNil and: [ attributes substrings includes: aString ]
]

{ #category : 'testing' }
LLVMFunction >> hasCall: aNamePrefix with: aString [
	"Whether an instruction calls a function whose name starts so, and contains aString, which may be empty."

	^ blocks anySatisfy: [ :block |
		  block instructions anySatisfy: [ :each |
			  (each includesSubstring: '@' , aNamePrefix) and: [ each includesSubstring: aString ] ] ]
]

{ #category : 'initialization' }
LLVMFunction >> initializeNamed: aName returnType: aRetType paramTypes: aParamTypes paramNames: aParamNames in: anLLVMModule [

	module := anLLVMModule.
	context := LLVMContext new.
	name := aName.
	linkage := nil.
	callingConv := nil.
	returnType := aRetType.
	paramTypes := aParamTypes asArray.
	paramNames := aParamNames asArray.
	attributes := 'nounwind'.
	blocks := OrderedCollection new.
	arguments := (1 to: paramTypes size) collect: [ :i |
		             | uniqueParamName |
		             uniqueParamName := context uniqueName: (paramNames at: i).
		             LLVMValue
			             argument: uniqueParamName
			             type: (paramTypes at: i) ]
]

{ #category : 'accessing' }
LLVMFunction >> linkage [

	^ linkage
]

{ #category : 'accessing' }
LLVMFunction >> linkage: aLinkageStringOrNil [

	linkage := aLinkageStringOrNil
]

{ #category : 'accessing' }
LLVMFunction >> module [

	^ module
]

{ #category : 'accessing' }
LLVMFunction >> name [

	^ name
]

{ #category : 'accessing' }
LLVMFunction >> paramNames [

	^ paramNames
]

{ #category : 'accessing' }
LLVMFunction >> paramTypes [

	^ paramTypes
]

{ #category : 'printing' }
LLVMFunction >> printOn: aStream [

	super printOn: aStream.
	aStream
		nextPut: $(;
		nextPut: $@;
		nextPutAll: name;
		nextPut: $)
]

{ #category : 'accessing' }
LLVMFunction >> returnType [

	^ returnType
]

{ #category : 'accessing' }
LLVMFunction >> setParameterAttributes: anAttrStringOrNil at: oneBasedIndex [

	(arguments at: oneBasedIndex) parameterAttributes: anAttrStringOrNil
]
