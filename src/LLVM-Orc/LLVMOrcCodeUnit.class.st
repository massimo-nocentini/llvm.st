"
I represent a compiled LLVM ORC code unit managed by `LLVMOrcEngine` (`LLVMOrcPlugin`).
I track my plugin unit handle, owning VM session, retirement state, and registered `LLVMOrcInstalledMethod` entries.
"
Class {
	#name : 'LLVMOrcCodeUnit',
	#superclass : 'Object',
	#instVars : [
		'engine',
		'handle',
		'name',
		'optLevel',
		'session',
		'isRetired',
		'installedMethods',
		'isUffiStub'
	],
	#category : 'LLVM-Orc',
	#package : 'LLVM-Orc'
}

{ #category : 'instance creation' }
LLVMOrcCodeUnit class >> engine: anEngine handle: handleInteger name: aNameString optLevel: optInteger [

	^ self new
		  initializeEngine: anEngine
		  handle: handleInteger
		  name: aNameString
		  optLevel: optInteger;
		  yourself
]

{ #category : 'private' }
LLVMOrcCodeUnit >> addInstalledMethod: anInstalledMethod [

	installedMethods add: anInstalledMethod
]

{ #category : 'accessing' }
LLVMOrcCodeUnit >> engine [

	^ engine
]

{ #category : 'accessing' }
LLVMOrcCodeUnit >> handle [

	^ handle
]

{ #category : 'initialization' }
LLVMOrcCodeUnit >> initialize [

	super initialize.
	isUffiStub := false
]

{ #category : 'initialization' }
LLVMOrcCodeUnit >> initializeEngine: anEngine handle: handleInteger name: aNameString optLevel: optInteger [

	engine := anEngine.
	handle := handleInteger.
	name := aNameString.
	optLevel := optInteger.
	session := Smalltalk session.
	isRetired := false.
	isUffiStub := false.
	installedMethods := OrderedCollection new
]

{ #category : 'testing' }
LLVMOrcCodeUnit >> isUffiStub [

	^ isUffiStub == true
]

{ #category : 'testing' }
LLVMOrcCodeUnit >> isUffiStubOrNil [

	^ isUffiStub
]

{ #category : 'accessing' }
LLVMOrcCodeUnit >> isUffiStub: aBoolean [

	isUffiStub := aBoolean == true
]

{ #category : 'accessing' }
LLVMOrcCodeUnit >> installedMethods [

	^ installedMethods copy
]

{ #category : 'testing' }
LLVMOrcCodeUnit >> isRetired [

	^ isRetired == true or: [ session ~~ Smalltalk session ]
]

{ #category : 'testing' }
LLVMOrcCodeUnit >> isValid [

	^ self isRetired not
]

{ #category : 'private' }
LLVMOrcCodeUnit >> markRetired [

	isRetired := true.
	installedMethods do: [ :m | m markRetired ]
]

{ #category : 'accessing' }
LLVMOrcCodeUnit >> name [

	^ name
]

{ #category : 'accessing' }
LLVMOrcCodeUnit >> optLevel [

	^ optLevel
]

{ #category : 'printing' }
LLVMOrcCodeUnit >> printOn: aStream [

	super printOn: aStream.
	aStream
		nextPut: $(;
		nextPutAll: (name ifNil: [ '?' ]);
		nextPutAll: ' #';
		print: handle;
		nextPutAll: (self isValid ifTrue: [ ' live' ] ifFalse: [ ' retired' ]);
		nextPut: $)
]

{ #category : 'registration' }
LLVMOrcCodeUnit >> registerEntry: zeroBasedIndex method: aCompiledMethod flags: flagsInteger [

	^ engine
		  registerUnit: self
		  entry: zeroBasedIndex
		  method: aCompiledMethod
		  flags: flagsInteger
]

{ #category : 'lifecycle' }
LLVMOrcCodeUnit >> retire [
	"Retire this code unit and all of its registered method slots. Returns count of slots retired."

	self isValid ifFalse: [ ^ 0 ].
	^ engine retireCodeUnit: self
]

{ #category : 'accessing' }
LLVMOrcCodeUnit >> session [

	^ session
]
