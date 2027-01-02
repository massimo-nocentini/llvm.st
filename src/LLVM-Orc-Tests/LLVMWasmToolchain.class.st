"
I make WebAssembly programs: `opt` and `llc` for wasm32, `wasm-ld`, and `node` with the few functions of the C library that the programs of the tests use.
"
Class {
	#name : 'LLVMWasmToolchain',
	#superclass : 'LLVMToolchain',
	#instVars : [
		'features'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'accessing' }
LLVMWasmToolchain >> features: aString [
	"Those of -mattr, such as +tail-call."

	features := aString
]

{ #category : 'initialization' }
LLVMWasmToolchain >> initialize [

	super initialize.
	features := '+tail-call'
]

{ #category : 'private' }
LLVMWasmToolchain >> linkerArguments [

	^ '--no-entry --export=main --export=__heap_base --allow-undefined program.o -o program.wasm'
]

{ #category : 'private' }
LLVMWasmToolchain >> linkerName [

	^ 'wasm-ld'
]

{ #category : 'testing' }
LLVMWasmToolchain >> missingTools [

	^ (self missingToolIn: #( 'wasm-ld' 'node' ) from: 'WebAssembly tools not available') ifNil: [
		  super missingTools ifNil: [
			  self run: 'llc' with: '--version > targets.txt'.
			  ((directory / 'targets.txt') contents includesSubstring: 'wasm32')
				  ifTrue: [ nil ]
				  ifFalse: [ 'WebAssembly tools not available: llc has no target wasm32' ] ] ]
]

{ #category : 'private' }
LLVMWasmToolchain >> objectFlags [

	^ ''
]

{ #category : 'accessing' }
LLVMWasmToolchain >> pointerSize [

	^ 4
]

{ #category : 'private' }
LLVMWasmToolchain >> problemOf: exitCode [
	"node ignores SIGXFSZ, and the write fails."

	^ super problemOf: ((self errorText includesSubstring: 'EFBIG') ifTrue: [ 128 + 25 ] ifFalse: [ exitCode ])
]

{ #category : 'private' }
LLVMWasmToolchain >> programCommand [

	self write: self script to: 'run.js'.
	^ '"' , (self class toolNamed: 'node') , '" run.js'
]

{ #category : 'private' }
LLVMWasmToolchain >> script [
	"The functions of the C library that the programs import. A size is an i64, which is a BigInt here. A program that frees
	a block twice, or not at all, ends with an error."

	^ 'const fs = require("fs");
const blocks = new Set();
let memory, top;
const print = (text) => fs.writeSync(1, text);
const read = (from) => {
  const bytes = new Uint8Array(memory.buffer);
  return new TextDecoder().decode(bytes.slice(from, bytes.indexOf(0, from)));
};
const allocate = (align, size) => {
  const at = Math.ceil(top / align) * align;
  top = at + Number(size);
  while (top > memory.buffer.byteLength) memory.grow(1);
  new Uint8Array(memory.buffer, at, Number(size)).fill(0xA5);
  blocks.add(at);
  return at;
};
const fail = (text) => { console.error(text); process.exit(1); };
const env = {
  printf: (format, args) => {
    const numbers = new DataView(memory.buffer, args);
    let at = 0;
    print(read(format).replace(/%d/g, () => numbers.getInt32(4 * at++, true)));
    return 0;
  },
  puts: (at) => { print(read(at) + "\n"); return 0; },
  putchar: (code) => { print(String.fromCharCode(code)); return code; },
  malloc: (size) => allocate(16, size),
  aligned_alloc: (align, size) => allocate(Number(align), size),
  free: (at) => { if (at !== 0 && !blocks.delete(at)) fail("free of a block that is not in use"); },
  exit: () => process.exit(0)
};
const program = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync("program.wasm")), { env });
memory = program.exports.memory;
top = program.exports.__heap_base.value;
program.exports.main();
if (blocks.size > 0) fail("blocks of malloc that were not freed: " + blocks.size);
'
]

{ #category : 'private' }
LLVMWasmToolchain >> targetFlags [

	^ ' -mtriple=wasm32-unknown-unknown -mattr=' , features
]
