"
I represent a live or retired ORC-compiled method slot registered in `pharo-vm`'s dynamic AOT registry via `LLVMOrcEngine`.
"
Class {
	#name : 'LLVMOrcInstalledMethod',
	#superclass : 'Object',
	#instVars : [
		'engine',
		'unit',
		'slotHandle',
		'method',
		'methodClass',
		'selector',
		'entryIndex',
		'flags',
		'artifact',
		'session',
		'isRetired'
	],
	#category : 'LLVM-Orc',
	#package : 'LLVM-Orc'
}

{ #category : 'instance creation' }
LLVMOrcInstalledMethod class >> engine: anEngine unit: aCodeUnit slotHandle: slotHandleInt method: aCompiledMethod entryIndex: zeroBasedIdx flags: flagsInt artifact: anArtifactOrNil [

	^ self new
		  initializeEngine: anEngine
		  unit: aCodeUnit
		  slotHandle: slotHandleInt
		  method: aCompiledMethod
		  entryIndex: zeroBasedIdx
		  flags: flagsInt
		  artifact: anArtifactOrNil;
		  yourself
]

{ #category : 'accessing' }
LLVMOrcInstalledMethod >> artifact [

	^ artifact
]

{ #category : 'accessing' }
LLVMOrcInstalledMethod >> engine [

	^ engine
]

{ #category : 'accessing' }
LLVMOrcInstalledMethod >> entryIndex [

	^ entryIndex
]

{ #category : 'accessing' }
LLVMOrcInstalledMethod >> flags [

	^ flags
]

{ #category : 'stats' }
LLVMOrcInstalledMethod >> hits [

	^ self stats at: #hits
]

{ #category : 'initialization' }
LLVMOrcInstalledMethod >> initializeEngine: anEngine unit: aCodeUnit slotHandle: slotHandleInt method: aCompiledMethod entryIndex: zeroBasedIdx flags: flagsInt artifact: anArtifactOrNil [

	engine := anEngine.
	unit := aCodeUnit.
	slotHandle := slotHandleInt.
	method := aCompiledMethod.
	methodClass := aCompiledMethod methodClass.
	selector := aCompiledMethod selector.
	entryIndex := zeroBasedIdx.
	flags := flagsInt.
	artifact := anArtifactOrNil.
	session := Smalltalk session.
	isRetired := false
]

{ #category : 'testing' }
LLVMOrcInstalledMethod >> isRetired [

	^ isRetired == true or: [ session ~~ Smalltalk session ]
]

{ #category : 'testing' }
LLVMOrcInstalledMethod >> isValid [

	^ self isRetired not
]

{ #category : 'private' }
LLVMOrcInstalledMethod >> markRetired [

	isRetired := true
]

{ #category : 'accessing' }
LLVMOrcInstalledMethod >> method [

	^ method
]

{ #category : 'accessing' }
LLVMOrcInstalledMethod >> methodClass [

	^ methodClass
]

{ #category : 'printing' }
LLVMOrcInstalledMethod >> methodDisplayName [
	"Answer a readable 'ClassName>>#selector' label for diagnostics and status reports."

	| clsName |
	clsName := methodClass
		           ifNil: [ '<anonymous>' ]
		           ifNotNil: [ :cls | (cls name ifNil: [ cls printString ]) asString ].
	^ clsName , '>>#' , (selector ifNil: [ '?' ]) asString
]

{ #category : 'printing' }
LLVMOrcInstalledMethod >> printOn: aStream [

	super printOn: aStream.
	aStream
		nextPut: $(;
		print: methodClass;
		nextPutAll: '>>#';
		nextPutAll: (selector ifNil: [ '?' ]) asString;
		nextPutAll: ' slot=';
		print: slotHandle;
		nextPutAll: (self isValid ifTrue: [ ' live' ] ifFalse: [ ' retired' ]);
		nextPut: $)
]

{ #category : 'lifecycle' }
LLVMOrcInstalledMethod >> retire [
	"Retire my slot (and my owning single-entry unit if no other live methods remain on it)."

	self isValid ifFalse: [ ^ false ].
	^ engine retireInstalledMethod: self
]

{ #category : 'accessing' }
LLVMOrcInstalledMethod >> selector [

	^ selector
]

{ #category : 'accessing' }
LLVMOrcInstalledMethod >> session [

	^ session
]

{ #category : 'accessing' }
LLVMOrcInstalledMethod >> slotHandle [

	^ slotHandle
]

{ #category : 'stats' }
LLVMOrcInstalledMethod >> state [

	^ self stats at: #state
]

{ #category : 'stats' }
LLVMOrcInstalledMethod >> stats [

	^ engine slotStats: slotHandle
]

{ #category : 'accessing' }
LLVMOrcInstalledMethod >> unit [

	^ unit
]
