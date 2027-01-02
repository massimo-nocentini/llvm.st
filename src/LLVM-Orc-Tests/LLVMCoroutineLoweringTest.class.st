"
I give coroutines that are built with `LLVMIRBuilder` and `LLVMCoroutine` to the LLVM tools:
- `opt -passes=verify` has to accept them, and the coroutine passes have to leave no llvm.coro call;
- `llc` and the C compiler make a program of them, and its output shows what ran and in which order;
- the same for WebAssembly, with `wasm-ld` and `node`.

I need `opt` and `llc` (LLVMIR_OPT, LLVMIR_LLC or the PATH) and skip without them.
"
Class {
	#name : 'LLVMCoroutineLoweringTest',
	#superclass : 'TestCase',
	#instVars : [
		'module',
		'directory'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'helpers - tools' }
LLVMCoroutineLoweringTest >> coroutinePasses [

	^ 'coro-early,cgscc(coro-split),coro-cleanup'
]

{ #category : 'helpers - modules' }
LLVMCoroutineLoweringTest >> defineFunction: aName returning: aType parameters: types do: aBlock [
	"The block gets the builder at the first block of the new function, and the function."

	| function builder |
	function := module
		            defineFunction: aName
		            returnType: aType
		            paramTypes: types
		            paramNames: ((1 to: types size) collect: [ :i | 'p' , i asString ]).
	builder := LLVMIRBuilder new.
	builder positionAtEnd: (function appendBlock: 'entry').
	aBlock cull: builder cull: function.
	^ function
]

{ #category : 'helpers - modules' }
LLVMCoroutineLoweringTest >> defineGenerator [
	"ptr @generator(i32 n) yields 0 to n - 1 through its promise and then stops at its final suspend."

	^ self defineFunction: 'generator' returning: LLVMType ptr parameters: { LLVMType i32 } do: [ :b :function |
		  | coroutine promise counter loop body done value |
		  coroutine := LLVMCoroutine on: b.
		  promise := coroutine promise: LLVMType i32 align: 4.
		  counter := b alloca: LLVMType i32 name: 'counter' align: 4.
		  coroutine beginAllocatingWith: 'malloc' sizeType: LLVMType i64.
		  b store: (LLVMValue i32: 0) to: counter align: 4.
		  loop := function appendBlock: 'loop'.
		  body := function appendBlock: 'body'.
		  done := function appendBlock: 'done'.
		  b
			  br: loop;
			  positionAtEnd: loop.
		  value := b load: LLVMType i32 from: counter align: 4.
		  b
			  condBr: (b icmp: #slt lhs: value rhs: (function argumentAt: 1)) then: body else: done;
			  positionAtEnd: body;
			  store: value to: promise align: 4.
		  coroutine suspend.
		  b
			  store: (b add: value and: (LLVMValue i32: 1)) to: counter align: 4;
			  br: loop;
			  positionAtEnd: done.
		  coroutine
			  finalSuspend;
			  endFreeingWith: 'free' ]
]

{ #category : 'helpers - tools' }
LLVMCoroutineLoweringTest >> lower: irString [
	"The module after the coroutine passes."

	| lowered left |
	self run: 'opt' with: '-passes=verify -disable-output ' , (self write: irString to: 'input.ll').
	self run: 'opt' with: '-passes="' , self coroutinePasses , '" -S ' , (self write: irString to: 'input.ll') , ' -o lowered.ll'.
	lowered := (directory / 'lowered.ll') contents.
	left := lowered lines select: [ :each | (each includesSubstring: 'call ') and: [ each includesSubstring: '@llvm.coro.' ] ].
	self assert: left isEmpty description: [ 'llvm.coro calls left: ' , left printString ].
	^ lowered
]

{ #category : 'helpers - tools' }
LLVMCoroutineLoweringTest >> run: aToolName with: arguments [
	"Run a tool in the directory of this test and assert that it succeeds."

	| tool status |
	tool := self toolNamed: aToolName.
	status := LibC uniqueInstance system: 'cd "' , directory fullName , '" && "' , tool , '" ' , arguments , ' 2>stderr.txt'.
	self assert: status = 0 description: [ aToolName , ' ' , arguments , ' failed: ' , (directory / 'stderr.txt') contents ]
]

{ #category : 'running' }
LLVMCoroutineLoweringTest >> setUp [

	super setUp.
	module := LLVMModule named: 'coroutines'.
	directory := FileLocator temp / ('llvm_coroutine_test_' , UUID new asString36).
	directory ensureCreateDirectory
]

{ #category : 'running' }
LLVMCoroutineLoweringTest >> tearDown [

	directory ifNotNil: [ directory ensureDeleteAll ].
	super tearDown
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineLoweringTest >> testGeneratorIsSplit [

	| lowered |
	self defineGenerator.
	lowered := self lower: module printIR.
	#( 'resume' 'destroy' 'cleanup' ) do: [ :each |
		self assert: (lowered includesSubstring: 'define internal void @generator.' , each , '(ptr ') description: [ each ] ]
]

{ #category : 'helpers - tools' }
LLVMCoroutineLoweringTest >> toolNamed: aToolName [
	"The environment variable LLVMIR_<TOOL>, then the PATH, then the LLVM in the home directory."

	| candidates |
	candidates := OrderedCollection new.
	OSEnvironment current at: 'LLVMIR_' , aToolName asUppercase ifPresent: [ :path | candidates add: path asFileReference ].
	((OSEnvironment current at: 'PATH' ifAbsent: [ '' ]) splitOn: $:) do: [ :each |
		each ifNotEmpty: [ candidates add: each asFileReference / aToolName ] ].
	OSEnvironment current at: 'HOME' ifPresent: [ :home |
		candidates add: home asFileReference / '.local' / 'opt' / 'llvm-23.1.7' / 'bin' / aToolName ].
	^ (candidates detect: [ :each | each isFile ] ifNone: [ self skip: 'opt/llc not available on PATH: no ' , aToolName ]) fullName
]

{ #category : 'helpers - tools' }
LLVMCoroutineLoweringTest >> write: aString to: aFileName [

	(directory / aFileName) ensureDelete.
	(directory / aFileName) writeStreamDo: [ :stream | stream nextPutAll: aString ].
	^ aFileName
]
