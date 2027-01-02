"
Checks, without LLVM, that the IR of each pass holds together: every name is defined once, every name used is defined,
and every phi names the blocks that branch to its own.
"
Class {
	#name : 'LLVMGeneratedIrTest',
	#superclass : 'TestCase',
	#category : 'LLVM-VMBackend-Tests',
	#package : 'LLVM-VMBackend-Tests'
}

{ #category : 'helpers' }
LLVMGeneratedIrTest >> assertWellFormed: irText description: aString [

	| body |
	body := nil.
	irText linesDo: [ :each |
		| line |
		line := self withoutStrings: (LLVMCanonicalModule stripCommentFrom: each).
		(line beginsWith: 'define ') ifTrue: [ body := OrderedCollection new ].
		body ifNotNil: [ body add: line ].
		(body isNotNil and: [ line trimRight = '}' ]) ifTrue: [
			| defects |
			defects := self defectsOfFunction: body.
			self assert: defects isEmpty description: [ aString , ' ' , body first , ' ' , defects asArray printString ].
			body := nil ] ]
]

{ #category : 'helpers' }
LLVMGeneratedIrTest >> defectsOfFunction: lines [

	| defined used labels predecessors block phis defects |
	defects := OrderedCollection new.
	defined := (self localNamesIn: lines first) asSet.
	used := Set new.
	labels := Set new.
	predecessors := Dictionary new.
	phis := OrderedCollection new.
	block := '0'.
	lines allButFirst withIndexDo: [ :line :i |
		(LLVMCanonicalModule parseLabelLine: line)
			ifNotNil: [ :label |
				(labels includes: label) ifTrue: [ defects add: 'label twice: ' , label ].
				labels add: label.
				block := label ]
			ifNil: [
				| names |
				i = 1 ifTrue: [ labels add: block ].
				names := self localNamesIn: line.
				((line trimLeft beginsWith: '%') and: [ line includesSubstring: ' = ' ]) ifTrue: [
					(defined includes: names first) ifTrue: [ defects add: 'value twice: ' , names first ].
					defined add: names first.
					names := names allButFirst ].
				used addAll: names.
				(line includesSubstring: ' = phi ')
					ifTrue: [ phis add: block -> line ]
					ifFalse: [
						(LLVMCanonicalModule extractAllLabelRefsIn: line) do: [ :target |
							(predecessors at: target ifAbsentPut: [ Set new ]) add: block ] ] ] ].
	(predecessors keys reject: [ :each | labels includes: each ]) do: [ :each |
		defects add: 'no label: ' , each ].
	(used reject: [ :each | (defined includes: each) or: [ labels includes: each ] ]) do: [ :each |
		defects add: 'not defined: ' , each ].
	phis do: [ :each |
		| incoming |
		incoming := (each value splitOn: $]) allButLast collect: [ :pair |
			            (pair copyAfterLast: $,) trimBoth allButFirst ].
		incoming asSet = (predecessors at: each key ifAbsent: [ Set new ]) ifFalse: [
			defects add: 'phi: ' , each value ] ].
	^ defects
]

{ #category : 'helpers' }
LLVMGeneratedIrTest >> localNamesIn: line [

	| names position |
	names := OrderedCollection new.
	position := 0.
	[ (position := line indexOf: $% startingAt: position + 1) > 0 ] whileTrue: [
		names add: (LLVMCanonicalModule extractIdentifierFrom: line startingAt: position + 1) ].
	^ names
]

{ #category : 'tests' }
LLVMGeneratedIrTest >> testPass1WithJitStubsIsWellFormed [

	#( 'x86_64' 'aarch64' ) do: [ :arch |
		self
			assertWellFormed: (LLVMPass1NativeCompiler
					 compileCanonicalString: LLVMPass1NativeCompilerTest new miniCanonicalIr
					 arch: arch
					 os: 'linux'
					 withJIT: true
					 withAOT: true)
			description: arch ]
]

{ #category : 'tests' }
LLVMGeneratedIrTest >> testPass2StencilsAreWellFormed [

	#( 'x86_64' 'aarch64' ) do: [ :target |
		self
			assertWellFormed: (LLVMPass2StencilCompiler
					 compileCanonicalString: LLVMPass2StencilCompilerTest new miniCanonicalIr
					 target: target)
			description: target ]
]

{ #category : 'tests' }
LLVMGeneratedIrTest >> testWasmPass1IsWellFormed [

	#( true false ) do: [ :address32 |
		#( true false ) do: [ :aot |
			self
				assertWellFormed: (LLVMPass1WasmCompiler
						 compileCanonicalString: LLVMPass1WasmCompilerTest new miniCanonicalIr
						 address32: address32
						 withAOT: aot)
				description: 'wasm address32: ' , address32 printString ] ]
]

{ #category : 'helpers' }
LLVMGeneratedIrTest >> withoutStrings: line [

	| inString |
	(line includes: $") ifFalse: [ ^ line ].
	inString := false.
	^ line reject: [ :char |
		  char = $" ifTrue: [ inString := inString not ].
		  inString or: [ char = $" ] ]
]
