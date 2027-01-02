"
I give modules to the LLVM tools of this machine: `opt` lowers them. My files are in a directory of my own, which `release` deletes.
"
Class {
	#name : 'LLVMToolchain',
	#superclass : 'Object',
	#instVars : [
		'directory'
	],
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

{ #category : 'accessing' }
LLVMToolchain >> directory [

	^ directory
]

{ #category : 'initialization' }
LLVMToolchain >> initialize [

	super initialize.
	directory := FileLocator temp / ('llvm_toolchain_' , UUID new asString36).
	directory ensureCreateDirectory
]

{ #category : 'running' }
LLVMToolchain >> lower: aModule passes: passes [
	"The module after the verifier, which has to accept it, and these passes of opt."

	self run: 'opt' with: '-passes="verify,' , passes , '" -S ' , (self write: aModule printIR to: 'input.ll') , ' -o lowered.ll'.
	^ (directory / 'lowered.ll') contents
]

{ #category : 'testing' }
LLVMToolchain >> missingTools [
	"A text that names the first tool that this machine does not have, or nil."

	#( 'opt' 'llc' ) do: [ :each |
		(self class toolNamed: each) ifNil: [ ^ 'opt/llc not available on PATH: no ' , each ] ].
	^ nil
]

{ #category : 'initialize-release' }
LLVMToolchain >> release [
	"Delete my files. I cannot be used after that."

	directory ensureDeleteAll
]

{ #category : 'private' }
LLVMToolchain >> run: aToolName with: arguments [
	"Run a tool in my directory. Signal an error with its text when it fails."

	| tool status |
	tool := (self class toolNamed: aToolName) ifNil: [ self error: 'There is no ' , aToolName , ' on this machine' ].
	status := LibC uniqueInstance system: 'cd "' , directory fullName , '" && "' , tool , '" ' , arguments , ' 2>stderr.txt'.
	status = 0 ifFalse: [ self error: aToolName , ' ' , arguments , ' failed: ' , (directory / 'stderr.txt') contents ]
]

{ #category : 'private' }
LLVMToolchain >> write: aString to: aFileName [

	(directory / aFileName) ensureDelete.
	(directory / aFileName) writeStreamDo: [ :stream | stream nextPutAll: aString ].
	^ aFileName
]
