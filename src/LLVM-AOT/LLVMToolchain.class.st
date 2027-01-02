"
I give modules to the LLVM tools of this machine: `opt` lowers them. My files are in a directory of my own, which `release` deletes.
"
Class {
	#name : 'LLVMToolchain',
	#superclass : 'Object',
	#instVars : [
		'directory',
		'secondsToRun'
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

{ #category : 'private' }
LLVMToolchain >> compile: aModule passes: passes to: aFileType [
	"Lower the module and make program.o of it."

	self run: 'opt' with: '-passes="' , passes , '" ' , (self write: aModule printIR to: 'input.ll') , ' -o program.bc'.
	self run: 'llc' with: '-O2 -relocation-model=pic -filetype=' , aFileType , ' program.bc -o program.o'
]

{ #category : 'accessing' }
LLVMToolchain >> directory [

	^ directory
]

{ #category : 'initialization' }
LLVMToolchain >> initialize [

	super initialize.
	secondsToRun := 10.
	directory := FileLocator temp / ('llvm_toolchain_' , UUID new asString36).
	directory ensureCreateDirectory
]

{ #category : 'private' }
LLVMToolchain >> linkerName [
	"Only to link, with the C library of this machine."

	^ (self class toolNamed: 'clang') ifNil: [ 'cc' ] ifNotNil: [ 'clang' ]
]

{ #category : 'running' }
LLVMToolchain >> lower: aModule passes: passes [
	"The module after the verifier, which has to accept it, and these passes of opt."

	self run: 'opt' with: '-passes="verify,' , passes , '" -S ' , (self write: aModule printIR to: 'input.ll') , ' -o lowered.ll'.
	^ (directory / 'lowered.ll') contents
]

{ #category : 'private' }
LLVMToolchain >> missingToolIn: toolNames [
	"A text that names the first that this machine does not have, or nil."

	toolNames do: [ :each |
		(self class toolNamed: each) ifNil: [ ^ 'opt/llc not available on PATH: no ' , each ] ].
	^ nil
]

{ #category : 'testing' }
LLVMToolchain >> missingTools [
	"A text that names the first tool that this machine does not have to lower a module, or nil."

	^ self missingToolIn: #( 'opt' 'llc' )
]

{ #category : 'testing' }
LLVMToolchain >> missingToolsToRun [
	"As missingTools, with the linker that outputOf:passes: needs too."

	^ self missingToolIn: { 'opt'. 'llc'. self linkerName }
]

{ #category : 'running' }
LLVMToolchain >> outputOf: aModule passes: passes [
	"What the main function of the module prints, after these passes of opt. A program that needs more than secondsToRun:
	is stopped with an error."

	self compile: aModule passes: passes to: 'obj'.
	self run: self linkerName with: 'program.o -o program'.
	self runProgram.
	^ (directory / 'output.txt') contents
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
LLVMToolchain >> runProgram [
	"The shell sets the limit of processor time. macOS has no command for a limit, but every shell has ulimit."

	| status |
	status := LibC uniqueInstance system:
		          'cd "' , directory fullName , '" && { ulimit -c 0 && ulimit -S -t ' , secondsToRun printString
		          , ' && ./program > output.txt; } 2>stderr.txt'.
	status = 0 ifFalse: [ self error: 'The program was stopped after ' , secondsToRun printString , ' s of processor time' ]
]

{ #category : 'accessing' }
LLVMToolchain >> secondsToRun: anInteger [
	"The processor time that a program of outputOf:passes: may use."

	secondsToRun := anInteger
]

{ #category : 'private' }
LLVMToolchain >> write: aString to: aFileName [

	(directory / aFileName) ensureDelete.
	(directory / aFileName) writeStreamDo: [ :stream | stream nextPutAll: aString ].
	^ aFileName
]
