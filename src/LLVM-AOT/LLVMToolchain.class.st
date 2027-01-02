"
I give modules to the LLVM tools of this machine:
- `lower:passes:` answers the text after the passes of `opt`;
- `outputOf:passes:` makes a program with `llc` and the C compiler and answers what it prints, `assemblyOf:passes:` stops after `llc`.

Ask `missingTools` or `missingToolsToRun` before: they answer a text for the user, or nil. A tool or a program that fails is an `Error` with what it wrote to stderr. The image waits for a program, so that has limits: `secondsToRun:` of processor time, and 10 MB of output.

My files are in a directory of my own. Send `release` to delete them:

```smalltalk
| module toolchain |
module := LLVMModule named: 'answer'.
module defineFunction: 'main' returnType: LLVMType i32 paramTypes: {  } do: [ :b |
	b
		printLine: 'the answer is %d' with: { LLVMValue i32: 42 };
		ret: (LLVMValue i32: 0) ].
toolchain := LLVMToolchain new.
[ toolchain missingToolsToRun ifNil: [ toolchain outputOf: module passes: 'default<O2>' ] ] ensure: [ toolchain release ]
```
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

{ #category : 'running' }
LLVMToolchain >> assemblyOf: aModule passes: passes [
	"The text that llc writes after these passes of opt."

	self compile: aModule passes: passes to: 'asm'.
	^ (directory / 'program.o') contents
]

{ #category : 'private' }
LLVMToolchain >> compile: aModule passes: passes to: aFileType [
	"Lower the module and make program.o of it."

	self run: 'opt' with: '-passes="' , passes , '"' , self targetFlags , ' ' , (self write: aModule printIR to: 'input.ll') , ' -o program.bc'.
	self run: 'llc' with: '-O2' , self objectFlags , ' -filetype=' , aFileType , self targetFlags , ' program.bc -o program.o'
]

{ #category : 'accessing' }
LLVMToolchain >> coroutinePasses [
	"The smallest pipeline that lowers coroutines. default<O0> to default<O3> have these passes too."

	^ 'coro-early,cgscc(coro-split),coro-cleanup'
]

{ #category : 'accessing' }
LLVMToolchain >> directory [

	^ directory
]

{ #category : 'private' }
LLVMToolchain >> errorText [
	"What the last command wrote to stderr."

	^ (directory / 'stderr.txt') contents
]

{ #category : 'private' }
LLVMToolchain >> exitCodeOf: aCommand [
	"Run the shell command in my directory. As in the shell, 128 and the number of the signal stand for a command that a
	signal ended."

	| status signal |
	status := LibC uniqueInstance system: 'cd "' , directory fullName , '" && { ' , aCommand , '; } 2>stderr.txt'.
	signal := status bitAnd: 127.
	^ signal = 0 ifTrue: [ status bitShift: -8 ] ifFalse: [ signal + 128 ]
]

{ #category : 'initialization' }
LLVMToolchain >> initialize [

	super initialize.
	secondsToRun := 10.
	directory := FileLocator temp / ('llvm_toolchain_' , UUID new asString36).
	directory ensureCreateDirectory
]

{ #category : 'private' }
LLVMToolchain >> linkerArguments [

	^ 'program.o -o program'
]

{ #category : 'private' }
LLVMToolchain >> linkerName [
	"Only to link, with the C library of this machine."

	^ (self class toolNamed: 'clang') ifNil: [ 'cc' ] ifNotNil: [ 'clang' ]
]

{ #category : 'running' }
LLVMToolchain >> lower: aModule passes: passes [
	"The module after the verifier, which has to accept it, and these passes of opt."

	self run: 'opt' with: '-passes="verify,' , passes , '" -S' , self targetFlags , ' ' , (self write: aModule printIR to: 'input.ll')
		, ' -o lowered.ll'.
	^ (directory / 'lowered.ll') contents
]

{ #category : 'private' }
LLVMToolchain >> missingToolIn: toolNames from: aText [
	"The text with the name of the first tool that this machine does not have, or nil."

	toolNames do: [ :each | (self class toolNamed: each) ifNil: [ ^ aText , ': no ' , each ] ].
	^ nil
]

{ #category : 'testing' }
LLVMToolchain >> missingTools [
	"A text that names the first tool that this machine does not have to lower a module, or nil."

	^ self missingToolIn: #( 'opt' 'llc' ) from: 'opt/llc not available on PATH'
]

{ #category : 'testing' }
LLVMToolchain >> missingToolsToRun [
	"As missingTools, with the linker that outputOf:passes: needs too."

	^ self missingTools ifNil: [ self missingToolIn: { self linkerName } from: 'opt/llc not available on PATH' ]
]

{ #category : 'private' }
LLVMToolchain >> objectFlags [
	"Of llc."

	^ ' -relocation-model=pic'
]

{ #category : 'running' }
LLVMToolchain >> outputOf: aModule passes: passes [
	"What the main function of the module prints, after these passes of opt. A program that needs more than secondsToRun:
	is stopped with an error."

	self compile: aModule passes: passes to: 'obj'.
	self run: self linkerName with: self linkerArguments.
	self runProgram.
	^ (directory / 'output.txt') contents
]

{ #category : 'accessing' }
LLVMToolchain >> pointerSize [
	"Of the programs, in bytes."

	^ 8
]

{ #category : 'private' }
LLVMToolchain >> problemOf: exitCode [
	"Of a program that failed. SIGXCPU is signal 24 and SIGXFSZ 25, on Linux and macOS."

	exitCode = (128 + 24) ifTrue: [ ^ 'was stopped after ' , secondsToRun printString , ' s of processor time' ].
	exitCode = (128 + 25) ifTrue: [ ^ 'was stopped because it printed too much' ].
	^ 'failed with exit code ' , exitCode printString , ': ' , self errorText
]

{ #category : 'private' }
LLVMToolchain >> programCommand [

	^ './program'
]

{ #category : 'initialize-release' }
LLVMToolchain >> release [
	"Delete my files. I cannot be used after that."

	directory ensureDeleteAll
]

{ #category : 'private' }
LLVMToolchain >> run: aToolName with: arguments [
	"Run a tool. Signal an error with its text when it fails."

	| tool |
	tool := (self class toolNamed: aToolName) ifNil: [ self error: 'There is no ' , aToolName , ' on this machine' ].
	(self exitCodeOf: '"' , tool , '" ' , arguments) = 0 ifFalse: [
		self error: aToolName , ' ' , arguments , ' failed: ' , self errorText ]
]

{ #category : 'private' }
LLVMToolchain >> runProgram [
	"The shell sets the limits of processor time and of the size of a file, here 10 MB in blocks of 512 bytes. macOS has no
	command for a limit, but every shell has ulimit."

	| exitCode |
	exitCode := self exitCodeOf: 'ulimit -c 0 && ulimit -S -f 20000 && ulimit -S -t ' , secondsToRun printString , ' && '
		            , self programCommand , ' > output.txt'.
	exitCode = 0 ifFalse: [ self error: 'The program ' , (self problemOf: exitCode) ]
]

{ #category : 'accessing' }
LLVMToolchain >> secondsToRun: anInteger [
	"The processor time that a program of outputOf:passes: may use."

	secondsToRun := anInteger
]

{ #category : 'private' }
LLVMToolchain >> targetFlags [
	"Of opt and llc. Without any they work for this machine."

	^ ''
]

{ #category : 'private' }
LLVMToolchain >> write: aString to: aFileName [

	(directory / aFileName) ensureDelete.
	(directory / aFileName) writeStreamDo: [ :stream | stream nextPutAll: aString ].
	^ aFileName
]
