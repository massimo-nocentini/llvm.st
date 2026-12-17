"
I provide deterministic SSA register naming, basic-block label naming, and numbered metadata node allocation (`!0`, `!1`, ...) for an `LLVMModule`.
"
Class {
	#name : 'LLVMContext',
	#superclass : 'Object',
	#instVars : [
		'registerCounter',
		'labelCounter',
		'usedLabels',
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

{ #category : 'initialization' }
LLVMContext >> initialize [

	super initialize.
	registerCounter := 0.
	labelCounter := 0.
	usedLabels := Set new.
	metadataNodes := OrderedCollection new
]

{ #category : 'accessing' }
LLVMContext >> metadataNodes [

	^ metadataNodes copy
]

{ #category : 'naming' }
LLVMContext >> nextLabel: aPrefixString [

	| candidate |
	candidate := aPrefixString , '_' , labelCounter asString.
	labelCounter := labelCounter + 1.
	[ usedLabels includes: candidate ] whileTrue: [
		candidate := aPrefixString , '_' , labelCounter asString.
		labelCounter := labelCounter + 1 ].
	usedLabels add: candidate.
	^ candidate
]

{ #category : 'naming' }
LLVMContext >> nextName: aPrefixString [

	| name |
	name := aPrefixString , registerCounter asString.
	registerCounter := registerCounter + 1.
	^ name
]

{ #category : 'naming' }
LLVMContext >> resetFunctionNaming [

	registerCounter := 0.
	labelCounter := 0.
	usedLabels := Set new
]

{ #category : 'naming' }
LLVMContext >> uniqueLabel: aPreferredLabelString [

	| candidate |
	(usedLabels includes: aPreferredLabelString) ifFalse: [
		usedLabels add: aPreferredLabelString.
		^ aPreferredLabelString ].
	candidate := aPreferredLabelString , '_' , labelCounter asString.
	labelCounter := labelCounter + 1.
	[ usedLabels includes: candidate ] whileTrue: [
		candidate := aPreferredLabelString , '_' , labelCounter asString.
		labelCounter := labelCounter + 1 ].
	usedLabels add: candidate.
	^ candidate
]
