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
		'rawSlotIndex',
		'method',
		'methodClass',
		'selector',
		'entryIndex',
		'flags',
		'artifact',
		'installedAotEpoch',
		'session',
		'isRetired',
		'isUffiStub'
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

{ #category : 'accessing' }
LLVMOrcInstalledMethod >> flags: anInteger [

	flags := anInteger
]

{ #category : 'stats' }
LLVMOrcInstalledMethod >> hits [

	^ self stats at: #hits
]

{ #category : 'initialization' }
LLVMOrcInstalledMethod >> initialize [

	super initialize.
	isUffiStub := false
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
	installedAotEpoch := 0.
	rawSlotIndex := nil.
	session := Smalltalk session.
	isRetired := false.
	self isUffiStub: ((anArtifactOrNil notNil and: [ anArtifactOrNil isUffiStub ])
			 or: [
				 aCodeUnit notNil and: [
					 (aCodeUnit respondsTo: #isUffiStub) and: [ aCodeUnit isUffiStub ] ] ])
]

{ #category : 'testing' }
LLVMOrcInstalledMethod >> isUffiStub [

	(isUffiStub == true or: [ isUffiStub == false ]) ifTrue: [ ^ isUffiStub ].
	(unit notNil and: [
		 (unit respondsTo: #isUffiStubOrNil) and: [ unit isUffiStubOrNil notNil ] ])
		ifTrue: [ ^ unit isUffiStubOrNil == true ].
	^ ((flags ifNil: [ 0 ]) bitAnd: 32) ~= 0
]

{ #category : 'accessing' }
LLVMOrcInstalledMethod >> isUffiStub: aBoolean [

	isUffiStub := aBoolean == true
]

{ #category : 'accessing' }
LLVMOrcInstalledMethod >> installedAotEpoch [

	^ installedAotEpoch ifNil: [ 0 ]
]

{ #category : 'accessing' }
LLVMOrcInstalledMethod >> installedAotEpoch: anInteger [

	installedAotEpoch := anInteger ifNil: [ 0 ]
]

{ #category : 'testing' }
LLVMOrcInstalledMethod >> flagsLabel [
	"Answer the names of the flags that say when the code stops being valid, or an empty String."

	^ ' ' join: (Array streamContents: [ :s |
			   self isSpeculative ifTrue: [ s nextPut: 'SPECULATIVE' ].
			   self isLiteralKeyed ifTrue: [ s nextPut: 'LIT_KEYED' ] ])
]

{ #category : 'testing' }
LLVMOrcInstalledMethod >> isLiteralKeyed [
	"LLVMIR_AOT_FLAG_LIT_KEYED"

	^ ((flags ifNil: [ 0 ]) bitAnd: 32) ~= 0
]

{ #category : 'testing' }
LLVMOrcInstalledMethod >> isSpeculative [
	"LLVMIR_AOT_FLAG_SPECULATIVE"

	^ ((flags ifNil: [ 0 ]) bitAnd: 16) ~= 0
]

{ #category : 'testing' }
LLVMOrcInstalledMethod >> isEpochBound [
	"Answer true when my VM slot carries LLVMIR_AOT_FLAG_SPECULATIVE (16) or LLVMIR_AOT_FLAG_LIT_KEYED (32) and can therefore expire on g_aot_epoch or g_become_epoch advances."

	^ ((flags ifNil: [ 0 ]) bitAnd: 48) ~= 0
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

{ #category : 'accessing' }
LLVMOrcInstalledMethod >> rawSlotIndex [

	^ rawSlotIndex
]

{ #category : 'accessing' }
LLVMOrcInstalledMethod >> rawSlotIndex: anIntegerOrNil [

	rawSlotIndex := anIntegerOrNil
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
