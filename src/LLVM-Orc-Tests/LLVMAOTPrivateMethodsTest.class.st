"
I find private methods of the AOT compiler that nothing calls any more.
"
Class {
	#name : 'LLVMAOTPrivateMethodsTest',
	#superclass : 'TestCase',
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'helpers' }
LLVMAOTPrivateMethodsTest >> addSymbolsOf: aLiteral to: aSet [

	aLiteral isSymbol ifTrue: [ ^ aSet add: aLiteral ].
	aLiteral isArray ifTrue: [
		^ aLiteral do: [ :each | self addSymbolsOf: each to: aSet ] ].
	(aLiteral isKindOf: CompiledCode) ifTrue: [
		"The last literals are the own selector and class."
		1 to: aLiteral numLiterals - aLiteral literalsToSkip do: [ :i |
			self addSymbolsOf: (aLiteral literalAt: i) to: aSet ] ]
]

{ #category : 'tests' }
LLVMAOTPrivateMethodsTest >> testEveryPrivateMethodIsUsed [

	| used private unused |
	used := Set new.
	private := OrderedCollection new.
	(PackageOrganizer default packages select: [ :p | p name beginsWith: 'LLVM' ]) do: [ :p |
		p methods do: [ :m |
			self addSymbolsOf: m to: used.
			(p name = 'LLVM-AOT' and: [ m protocolName beginsWith: 'private' ]) ifTrue: [
				private add: m ] ] ].
	self assert: private isNotEmpty.
	unused := private reject: [ :m | used includes: m selector ].
	self assert: (unused collect: [ :m | m printString ]) sorted asArray equals: #(  )
]
