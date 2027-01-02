"
I run the coroutines of my superclass as WebAssembly: `opt` and `llc` for wasm32, `wasm-ld`, and `node` with the few functions of the C library that they use. My own tests show what needs the feature tail-call.

I need `wasm-ld`, `node` and an `llc` for WebAssembly, and skip without them.
"
Class {
	#name : 'LLVMCoroutineWasmTest',
	#superclass : 'LLVMCoroutineLoweringTest',
	#instVars : [
		'features'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'testing' }
LLVMCoroutineWasmTest class >> shouldInheritSelectors [

	^ true
]

{ #category : 'helpers - running' }
LLVMCoroutineWasmTest >> compile: passes to: aFileType [
	"Lower the module and make program.o of it."

	| target |
	target := ' -mtriple=wasm32-unknown-unknown -mattr=' , features , ' '.
	self run: 'opt' with: '-passes="' , passes , '"' , target , (self write: module printIR to: 'input.ll') , ' -o program.bc'.
	self run: 'llc' with: '-O2 -filetype=' , aFileType , target , 'program.bc -o program.o'
]

{ #category : 'helpers - running' }
LLVMCoroutineWasmTest >> outputWithPasses: passes [
	"The lines that the program prints, separated by spaces."

	self compile: passes to: 'obj'.
	self run: 'wasm-ld' with: '--no-entry --export=main --export=__heap_base --allow-undefined program.o -o program.wasm'.
	(directory / 'output.txt') ensureDelete.
	self run: 'node' with: (self write: self script to: 'run.js') , ' > output.txt'.
	^ ' ' join: (directory / 'output.txt') contents lines
]

{ #category : 'helpers - running' }
LLVMCoroutineWasmTest >> pointerSize [

	^ 4
]

{ #category : 'helpers - running' }
LLVMCoroutineWasmTest >> script [
	"The functions of the C library that the programs import. A size is an i64, which is a BigInt here."

	^ 'const fs = require("fs"), text = [];
let memory, top;
const read = (from) => {
  const bytes = new Uint8Array(memory.buffer);
  return new TextDecoder().decode(bytes.slice(from, bytes.indexOf(0, from)));
};
const allocate = (align, size) => {
  const at = Math.ceil(top / align) * align;
  top = at + Number(size);
  while (top > memory.buffer.byteLength) memory.grow(1);
  return at;
};
const env = {
  printf: (format, args) => {
    text.push(read(format).replace("%d", () => new DataView(memory.buffer).getInt32(args, true)));
    return 0;
  },
  puts: (at) => { text.push(read(at) + "\n"); return 0; },
  putchar: (code) => { text.push(String.fromCharCode(code)); return code; },
  malloc: (size) => allocate(16, size),
  aligned_alloc: (align, size) => allocate(Number(align), size),
  free: () => {},
  exit: () => { finish(); process.exit(0); }
};
const finish = () => fs.writeSync(1, text.join(""));
const program = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync("program.wasm")), { env });
memory = program.exports.memory;
top = program.exports.__heap_base.value;
program.exports.main();
finish();
'
]

{ #category : 'running' }
LLVMCoroutineWasmTest >> setUp [

	super setUp.
	features := '+tail-call'.
	#( 'wasm-ld' 'node' ) do: [ :each | self toolNamed: each ].
	self run: 'llc' with: '--version > targets.txt'.
	((directory / 'targets.txt') contents includesSubstring: 'wasm32') ifFalse: [
		self skip: 'WebAssembly tools not available: llc has no target wasm32' ]
]

{ #category : 'tests - tail calls' }
LLVMCoroutineWasmTest >> testAsyncSuspendIsATailCall [

	| pointer |
	self defineAsyncParts.
	module declareFunction: 'send' callingConv: 'swifttailcc' returnType: LLVMType void paramTypes: { LLVMType ptr. LLVMType ptr } attributes: nil.
	pointer := module addAsyncFunctionPointerNamed: 'worker.pointer' for: 'worker' contextSize: 16.
	(self defineFunction: 'worker' returning: LLVMType void parameters: { LLVMType ptr } do: [ :b :function |
		 | handle resume |
		 function callingConv: 'swifttailcc'.
		 handle := b
			           coroBegin: (b coroIdAsync: (function argumentAt: 1) align: 16 functionPointer: pointer size: 16)
			           memory: nil.
		 resume := b coroAsyncResume.
		 b
			 coroSuspendAsync: resume
			 projection: 'identity'
			 tailCall: 'send'
			 args: { resume. function argumentAt: 1 }
			 resumedWith: { LLVMType ptr }
			 contextIndex: 0;
			 coroEndAsync: handle unwind: false;
			 unreachable ]).
	#( '+tail-call' '-tail-call' ) with: #( true false ) do: [ :each :isTailCall |
		| calls |
		features := each.
		self compile: self coroutinePasses to: 'asm'.
		calls := (directory / 'program.o') contents lines collect: [ :line | line substrings ] thenSelect: [ :words |
			         words size = 2 and: [ words last = 'send' and: [ words first endsWith: 'call' ] ] ].
		self assert: calls asArray equals: { { (isTailCall ifTrue: [ 'return_call' ] ifFalse: [ 'call' ]). 'send' } } ]
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineWasmTest >> testGeneratorRuns [

	super testGeneratorRuns.
	self assert: (directory / 'program.wasm') exists description: 'program.wasm is missing'
]

{ #category : 'tests - tail calls' }
LLVMCoroutineWasmTest >> testSymmetricTransferNeedsTailCalls [

	features := '-tail-call'.
	self
		should: [ self testSymmetricTransferDoesNotGrowTheStack ]
		raise: TestFailure
		whoseDescriptionIncludes: 'Maximum call stack size exceeded'
		description: 'no error without tail calls'
]

{ #category : 'helpers - tools' }
LLVMCoroutineWasmTest >> toolNamed: aToolName [

	(#( 'wasm-ld' 'node' ) includes: aToolName) ifFalse: [ ^ super toolNamed: aToolName ].
	^ [ super toolNamed: aToolName ]
		  on: TestSkipped
		  do: [ self skip: 'WebAssembly tools not available: no ' , aToolName ]
]
