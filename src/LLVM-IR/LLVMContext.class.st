"
I provide deterministic SSA register naming, basic-block label naming, and numbered metadata node allocation (`!0`, `!1`, ...) for an `LLVMModule` and its `LLVMFunction`s.
"
Class {
	#name : 'LLVMContext',
	#superclass : 'Object',
	#instVars : [
		'registerCounter',
		'labelCounter',
		'usedNames',
		'metadataNodes'
	],
	#category : 'LLVM-IR',
	#package : 'LLVM-IR'
}

{ #category : 'metadata' }
LLVMContext >> addMetadataNode: aContentString [
	"Register a numbered metadata node `!n = !{...}` and return its 0-based integer id."

	| id |
	id := metadataNodes size.
	metadataNodes add: aContentString.
	^ id
]

{ #category : 'metadata' }
LLVMContext >> addMetadataNodeWithIdBlock: aBlock [
	"Register a numbered metadata node whose content depends on its allocated 0-based integer id (e.g., distinct self-referencing loop nodes)."

	| id |
	id := metadataNodes size.
	metadataNodes add: (aBlock value: id).
	^ id
]

{ #category : 'initialization' }
LLVMContext >> initialize [

	super initialize.
	registerCounter := 0.
	labelCounter := 0.
	usedNames := Set new.
	metadataNodes := OrderedCollection new
]

{ #category : 'accessing' }
LLVMContext >> metadataNodes [

	^ metadataNodes copy
]

{ #category : 'naming' }
LLVMContext >> nextLabel: aPrefixString [

	| base candidate |
	base := (aPrefixString isNil or: [ aPrefixString isEmpty ])
		        ifTrue: [ 'bb' ]
		        ifFalse: [ aPrefixString ].
	candidate := base , '.' , labelCounter asString.
	labelCounter := labelCounter + 1.
	[ usedNames includes: candidate ] whileTrue: [
		candidate := base , '.' , labelCounter asString.
		labelCounter := labelCounter + 1 ].
	usedNames add: candidate.
	^ candidate
]

{ #category : 'naming' }
LLVMContext >> nextName: aPrefixString [

	| base candidate |
	base := (aPrefixString isNil or: [ aPrefixString isEmpty ])
		        ifTrue: [ 'r' ]
		        ifFalse: [ aPrefixString ].
	candidate := base , '.' , registerCounter asString.
	registerCounter := registerCounter + 1.
	[ usedNames includes: candidate ] whileTrue: [
		candidate := base , '.' , registerCounter asString.
		registerCounter := registerCounter + 1 ].
	usedNames add: candidate.
	^ candidate
]

{ #category : 'naming' }
LLVMContext >> resetFunctionNaming [

	registerCounter := 0.
	labelCounter := 0.
	usedNames := Set new
]

{ #category : 'naming' }
LLVMContext >> uniqueLabel: aPreferredLabelString [

	| base |
	base := (aPreferredLabelString isNil or: [ aPreferredLabelString isEmpty ])
		        ifTrue: [ 'bb' ]
		        ifFalse: [ aPreferredLabelString ].
	(usedNames includes: base) ifFalse: [
		usedNames add: base.
		^ base ].
	^ self nextLabel: base
]

{ #category : 'naming' }
LLVMContext >> uniqueName: aPreferredNameString [

	| base |
	base := (aPreferredNameString isNil or: [ aPreferredNameString isEmpty ])
		        ifTrue: [ 'r' ]
		        ifFalse: [ aPreferredNameString ].
	(usedNames includes: base) ifFalse: [
		usedNames add: base.
		^ base ].
	^ self nextName: base
]
