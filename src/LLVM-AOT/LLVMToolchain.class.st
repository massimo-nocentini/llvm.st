"
I give modules to the LLVM tools of this machine.
"
Class {
	#name : 'LLVMToolchain',
	#superclass : 'Object',
	#category : 'LLVM-AOT',
	#package : 'LLVM-AOT'
}

{ #category : 'finding' }
LLVMToolchain class >> toolNamed: aToolName [
	"The path, or nil: the environment variable LLVMIR_<TOOL>, then the PATH, then the LLVM in the home directory."

	| environment candidates |
	environment := OSEnvironment current.
	candidates := OrderedCollection new.
	environment at: 'LLVMIR_' , aToolName asUppercase ifPresent: [ :path | candidates add: path asFileReference ].
	((environment at: 'PATH' ifAbsent: [ '' ]) splitOn: $:) do: [ :each |
		each ifNotEmpty: [ candidates add: each asFileReference / aToolName ] ].
	environment at: 'HOME' ifPresent: [ :home |
		candidates add: home asFileReference / '.local' / 'opt' / 'llvm-23.1.7' / 'bin' / aToolName ].
	^ candidates detect: [ :each | each isFile ] ifFound: [ :each | each fullName ] ifNone: [ nil ]
]

{ #category : 'testing' }
LLVMToolchain >> missingTools [
	"A text that names the first tool that this machine does not have, or nil."

	#( 'opt' 'llc' ) do: [ :each |
		(self class toolNamed: each) ifNil: [ ^ 'opt/llc not available on PATH: no ' , each ] ].
	^ nil
]
