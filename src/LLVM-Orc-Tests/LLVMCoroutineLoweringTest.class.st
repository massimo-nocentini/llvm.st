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

{ #category : 'helpers - running' }
LLVMCoroutineLoweringTest >> assertOutput: aString [

	self assertOutput: aString optimized: aString
]

{ #category : 'helpers - running' }
LLVMCoroutineLoweringTest >> assertOutput: aString optimized: anotherString [
	"Lower the module with the coroutine passes alone and with a whole pipeline, link a native program of each, run it."

	{ self coroutinePasses -> aString. 'default<O2>' -> anotherString } do: [ :each |
		| output |
		output := self outputWithPasses: each key.
		self assert: output = each value description: [
			'Expected ' , each value printString , ' with ' , each key , ', got ' , output printString ] ]
]

{ #category : 'helpers - tools' }
LLVMCoroutineLoweringTest >> compilerName [
	"Only to link, with the C library of this machine."

	^ [ self toolNamed: 'clang' ] on: TestSkipped do: [ :skip | skip return: (self toolNamed: 'cc') ]
]

{ #category : 'helpers - tools' }
LLVMCoroutineLoweringTest >> coroutinePasses [

	^ 'coro-early,cgscc(coro-split),coro-cleanup'
]

{ #category : 'helpers - modules' }
LLVMCoroutineLoweringTest >> defineAsker [
	"ptr @asker(i1 answer) awaits with the bool form and the function @ask, which answers what the coroutine got."

	self defineFunction: 'ask' returning: LLVMType i1 parameters: { LLVMType ptr. LLVMType ptr } do: [ :b :function |
		self print: 'ask' on: b.
		b ret: (b load: LLVMType i1 from: (function argumentAt: 1) align: 1) ].
	self defineFunction: 'tell' returning: LLVMType void parameters: { LLVMType ptr. LLVMType ptr } do: [ :b |
		self print: 'tell' on: b.
		b retVoid ].
	^ self defineFunction: 'asker' returning: LLVMType ptr parameters: { LLVMType i1 } do: [ :b :function |
		  | coroutine answer save suspend ready |
		  coroutine := LLVMCoroutine on: b.
		  answer := b alloca: LLVMType i1 name: 'answer' align: 1.
		  coroutine beginAllocatingWith: 'malloc' sizeType: LLVMType i64.
		  b store: (function argumentAt: 1) to: answer align: 1.
		  coroutine suspendAfterSave: [ b coroAwaitSuspendVoid: 'tell' awaiter: answer handle: coroutine handle ].
		  suspend := function appendBlock: 'suspend'.
		  ready := function appendBlock: 'ready'.
		  save := b coroSave: coroutine handle.
		  b
			  condBr: (b coroAwaitSuspendBool: 'ask' awaiter: answer handle: coroutine handle) then: suspend else: ready;
			  positionAtEnd: suspend;
			  switch: (b coroSuspend: save final: false)
			  default: coroutine suspendBlock
			  cases: { 0 -> ready. 1 -> coroutine cleanupBlock };
			  positionAtEnd: ready.
		  self print: 'ready' on: b.
		  coroutine
			  finalSuspend;
			  endFreeingWith: 'free' ]
]

{ #category : 'helpers - modules' }
LLVMCoroutineLoweringTest >> defineAsyncParts [
	"The functions of an async context { ptr resume, i32 value } of 16 bytes: @identity as projection, and @park, which
	keeps a resume function in the context. All but the projection are swifttailcc."

	self defineFunction: 'identity' returning: LLVMType ptr parameters: { LLVMType ptr } do: [ :b :function |
		b ret: (function argumentAt: 1) ].
	(self defineFunction: 'park' returning: LLVMType void parameters: { LLVMType ptr. LLVMType ptr } do: [ :b :function |
		 b
			 store: (function argumentAt: 1) to: (function argumentAt: 2) align: 8;
			 retVoid ]) callingConv: 'swifttailcc'.
	(self defineFunction: 'finish' returning: LLVMType void parameters: { LLVMType ptr } do: [ :b |
		 self print: 'finish' on: b.
		 b retVoid ]) callingConv: 'swifttailcc'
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
		  coroutine beginAllocatingWith: 'allocate' sizeType: LLVMType i64.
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
			  endFreeingWith: 'release' ]
]

{ #category : 'helpers - modules' }
LLVMCoroutineLoweringTest >> defineMain: aBlock [

	^ self defineFunction: 'main' returning: LLVMType i32 parameters: {  } do: [ :b |
		  aBlock value: b.
		  b ret: (LLVMValue i32: 0) ]
]

{ #category : 'helpers - modules' }
LLVMCoroutineLoweringTest >> defineSwap [
	"ptr @swap(ptr cell, ptr handle): the cell holds the coroutine that waits. I put the current one there and answer the
	other. swap:in:on: goes on with it."

	self defineFunction: 'swap' returning: LLVMType ptr parameters: { LLVMType ptr. LLVMType ptr } do: [ :b :function |
		| cell next |
		cell := function argumentAt: 1.
		next := b load: LLVMType ptr from: cell align: 8.
		b
			store: (function argumentAt: 2) to: cell align: 8;
			ret: next ]
]

{ #category : 'helpers - modules' }
LLVMCoroutineLoweringTest >> defineTracingAllocator [
	"malloc and free of the C library behind functions that print what they do."

	self defineFunction: 'allocate' returning: LLVMType ptr parameters: { LLVMType i64 } do: [ :b :function |
		self print: 'alloc' on: b.
		module declareFunction: 'malloc' returnType: LLVMType ptr paramTypes: { LLVMType i64 }.
		b ret: (b call: 'malloc' returnType: LLVMType ptr args: { function argumentAt: 1 }) ].
	self defineFunction: 'release' returning: LLVMType void parameters: { LLVMType ptr } do: [ :b :function |
		self print: 'free' on: b.
		module declareFunction: 'free' returnType: LLVMType void paramTypes: { LLVMType ptr }.
		b
			call: 'free' returnType: LLVMType void args: { function argumentAt: 1 };
			retVoid ]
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

{ #category : 'helpers - running' }
LLVMCoroutineLoweringTest >> outputWithPasses: passes [
	"The lines that the program prints, separated by spaces."

	self run: 'opt' with: '-passes="' , passes , '" ' , (self write: module printIR to: 'input.ll') , ' -o program.bc'.
	self run: 'llc' with: '-O2 -relocation-model=pic -filetype=obj program.bc -o program.o'.
	self run: self compilerName with: 'program.o -o program'.
	(directory / 'output.txt') ensureDelete.
	self run: (directory / 'program') fullName with: '> output.txt'.
	^ ' ' join: (directory / 'output.txt') contents lines
]

{ #category : 'helpers - running' }
LLVMCoroutineLoweringTest >> pointerSize [

	^ 8
]

{ #category : 'helpers - modules' }
LLVMCoroutineLoweringTest >> print: aStringOrValue on: aBuilder [
	"Emit a printf of a text or an i32."

	| isText name text |
	isText := aStringOrValue isString.
	text := isText ifTrue: [ aStringOrValue ] ifFalse: [ '%d' ].
	name := 'text.' , (isText ifTrue: [ text select: #isAlphaNumeric ] ifFalse: [ 'i32' ]).
	module
		addRawGlobalLine: '@' , name , ' = private constant [' , (text size + 2) asString , ' x i8] c"' , text , '\0A\00"';
		declareVariadicFunction: 'printf' returnType: LLVMType i32 paramTypes: { LLVMType ptr }.
	aBuilder
		callVariadic: 'printf'
		fixedParamTypes: { LLVMType ptr }
		returnType: LLVMType i32
		args: { LLVMValue global: name type: LLVMType ptr } , (isText ifTrue: [ {  } ] ifFalse: [ { aStringOrValue } ])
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

{ #category : 'helpers - modules' }
LLVMCoroutineLoweringTest >> swap: aCoroutine in: cellValue on: aBuilder [
	"The code between a save and its suspend that goes on with the coroutine in the cell."

	^ [ aBuilder coroAwaitSuspendHandle: 'swap' awaiter: cellValue handle: aCoroutine handle ]
]

{ #category : 'running' }
LLVMCoroutineLoweringTest >> tearDown [

	directory ifNotNil: [ directory ensureDeleteAll ].
	super tearDown
]

{ #category : 'tests - attributes' }
LLVMCoroutineLoweringTest >> testAllocaOutsideOfTheFrame [

	| resume |
	self defineFunction: 'f' returning: LLVMType ptr parameters: {  } do: [ :b |
		| coroutine inside outside |
		coroutine := LLVMCoroutine on: b.
		inside := b alloca: LLVMType i32 name: 'inside' align: 4.
		outside := b coroAllocaOutsideFrame: LLVMType i32 name: 'outside' align: 4.
		coroutine beginAllocatingWith: 'malloc' sizeType: LLVMType i64.
		module declareFunction: 'use' returnType: LLVMType void paramTypes: { LLVMType ptr. LLVMType ptr }.
		b call: 'use' returnType: LLVMType void args: { inside. outside }.
		coroutine suspend.
		b call: 'use' returnType: LLVMType void args: { inside. outside }.
		coroutine
			finalSuspend;
			endFreeingWith: 'free' ].
	self assert: (module printIR includesSubstring: '%outside = alloca i32, align 4, !coro.outside.frame !0').
	resume := (self lower: module printIR) lines.
	resume := resume allButFirst: (resume findFirst: [ :each | each includesSubstring: '@f.resume(ptr' ]).
	resume := resume copyUpTo: '}'.
	self assert: (resume anySatisfy: [ :each | each includesSubstring: '%outside = alloca i32' ]).
	self deny: (resume anySatisfy: [ :each | each includesSubstring: '%inside = alloca i32' ])
]

{ #category : 'tests - async' }
LLVMCoroutineLoweringTest >> testAsyncContextAllocIsLeftToOtherPasses [

	| pointer lowered |
	pointer := module addAsyncFunctionPointerNamed: 'pointer' for: 'f' contextSize: 16.
	self defineFunction: 'f' returning: LLVMType void parameters: { LLVMType ptr } do: [ :b :function |
		b
			coroAsyncContextDealloc: (b coroAsyncContextAlloc: pointer with: (function argumentAt: 1));
			retVoid ].
	self run: 'opt' with: '-passes=verify -disable-output ' , (self write: module printIR to: 'input.ll').
	self run: 'opt' with: '-passes="' , self coroutinePasses , '" -S input.ll -o lowered.ll'.
	lowered := (directory / 'lowered.ll') contents.
	self assert: (lowered includesSubstring: '= call ptr @llvm.coro.async.context.alloc(ptr @pointer, ptr %p1)').
	self assert: (lowered includesSubstring: 'call void @llvm.coro.async.context.dealloc(ptr ')
]

{ #category : 'tests - async' }
LLVMCoroutineLoweringTest >> testAsyncCoroutineRuns [

	| pointer worker valueOf |
	self defineAsyncParts.
	pointer := module addAsyncFunctionPointerNamed: 'worker.pointer' for: 'worker' contextSize: 16.
	valueOf := [ :b :context | b load: LLVMType i32 from: (b gepI8: context offset: 8) align: 8 ].
	"Prints the value that it finds in its context, parks, and prints the sum with the value of then."
	worker := module defineFunction: 'worker' returnType: LLVMType void paramTypes: { LLVMType ptr } paramNames: #( 'context' ).
	worker callingConv: 'swifttailcc'.
	LLVMIRBuilder new in: [ :b |
		| handle first resume resumed second |
		b positionAtEnd: (worker appendBlock: 'entry').
		handle := b
			          coroBegin: (b coroIdAsync: (worker argumentAt: 1) align: 16 functionPointer: pointer size: 16)
			          memory: nil.
		first := valueOf value: b value: (worker argumentAt: 1).
		self print: first on: b.
		resume := b coroAsyncResume.
		resumed := b
			           coroSuspendAsync: resume
			           projection: 'identity'
			           tailCall: 'park'
			           args: { resume. worker argumentAt: 1 }
			           resumedWith: { LLVMType ptr }
			           contextIndex: 0.
		second := valueOf value: b value: (b extractValue: resumed index: 0).
		self print: (b add: first and: second) on: b.
		b
			coroEndAsync: handle unwind: false tailCall: 'finish' args: { b extractValue: resumed index: 0 };
			unreachable ].
	self defineMain: [ :b |
		| size context call |
		size := b load: LLVMType i32 from: (b gepI8: pointer offset: 4) align: 4.
		self print: (b zext: (b icmp: #ugt lhs: size rhs: (LLVMValue i32: 16)) to: LLVMType i32) on: b.
		module declareFunction: 'malloc' returnType: LLVMType ptr paramTypes: { LLVMType i64 }.
		context := b call: 'malloc' returnType: LLVMType ptr args: { b zext: size to: LLVMType i64 }.
		call := [ :target :value |
		        b store: (LLVMValue i32: value) to: (b gepI8: context offset: 8) align: 8.
		        b
			        callIndirect: target
			        callingConv: 'swifttailcc'
			        returnType: LLVMType void
			        paramTypes: { LLVMType ptr }
			        args: { context }
			        name: '' ].
		call value: (b coroPrepareAsync: worker) value: 5.
		self print: 'parked' on: b.
		call value: (b load: LLVMType ptr from: context align: 8) value: 7 ].
	self assertOutput: '1 5 parked 12 finish'
]

{ #category : 'tests - async' }
LLVMCoroutineLoweringTest >> testAsyncSizeReplaceCopiesTheFinalSize [

	| first second lowered size |
	first := module addAsyncFunctionPointerNamed: 'first' for: 'main' contextSize: 16.
	second := module addAsyncFunctionPointerNamed: 'second' for: 'main' contextSize: 48.
	self defineMain: [ :b | b coroAsyncSizeReplace: first from: second ].
	lowered := self lower: module printIR.
	size := [ :name |
	        (lowered lines detect: [ :each | each beginsWith: '@' , name , ' = ' ]) substrings: ' ' ].
	self assert: ((size value: 'first') last: 3) equals: #( 'i32' '48' '}>' ).
	self assert: ((size value: 'second') last: 3) equals: #( 'i32' '48' '}>' )
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineLoweringTest >> testAwaitSuspendVoidAndBool [

	self defineAsker.
	self defineMain: [ :b |
		| handle |
		#( false true ) do: [ :answer |
			handle := b call: 'asker' returnType: LLVMType ptr args: { LLVMValue i1: answer }.
			b coroResume: handle.
			self print: (b zext: (b coroDone: handle) to: LLVMType i32) on: b ].
		b coroResume: handle.
		self print: (b zext: (b coroDone: handle) to: LLVMType i32) on: b.
		b coroDestroy: handle ].
	self assertOutput: 'tell ask ready 1 tell ask 0 ready 1'
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineLoweringTest >> testCleanupWithABranch [
	"An owner destroys the coroutine inside of it, if there is one."

	self defineFunction: 'owner' returning: LLVMType ptr parameters: { LLVMType ptr } do: [ :b :function |
		| coroutine inner |
		inner := function argumentAt: 1.
		coroutine := LLVMCoroutine on: b.
		coroutine
			beginAllocatingWith: 'malloc' sizeType: LLVMType i64;
			suspend;
			finalSuspend;
			endFreeingWith: 'free' after: [
				| destroy next |
				destroy := function appendBlock: 'destroy'.
				next := function appendBlock: 'next'.
				b
					condBr: (b icmp: #ne lhs: inner rhs: LLVMValue nullPtr) then: destroy else: next;
					positionAtEnd: destroy;
					coroDestroy: inner;
					br: next;
					positionAtEnd: next.
				self print: 'closed' on: b ] ].
	self defineMain: [ :b |
		| inner |
		inner := b call: 'owner' returnType: LLVMType ptr args: { LLVMValue nullPtr }.
		b coroDestroy: (b call: 'owner' returnType: LLVMType ptr args: { inner }).
		self print: 'end' on: b ].
	self assertOutput: 'closed closed end'
]

{ #category : 'tests - elision' }
LLVMCoroutineLoweringTest >> testCoroElideRemovesTheAllocation [
	"The pass wants the split coroutine inlined into the function that destroys it."

	self defineTracingAllocator.
	self defineGenerator.
	self defineMain: [ :b |
		| handle |
		handle := b call: 'generator' returnType: LLVMType ptr args: { LLVMValue i32: 3 }.
		b coroResume: handle.
		self print: (b load: LLVMType i32 from: (b coroPromise: handle align: 4) align: 4) on: b.
		b coroDestroy: handle ].
	self assert: (self outputWithPasses: 'coro-early,cgscc(coro-split,inline),coro-cleanup') equals: 'alloc 1 free'.
	self
		assert: (self outputWithPasses: 'coro-early,cgscc(coro-split,inline,function(coro-elide)),coro-cleanup')
		equals: '1'
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineLoweringTest >> testCustomAbiIsAcceptedUntilCoroSplit [

	| lowered |
	self defineFunction: 'f' returning: LLVMType ptr parameters: { LLVMType ptr } do: [ :b :function |
		| id handle suspend cleanup |
		id := b coroIdAlign: 0 promise: nil.
		handle := b coroBegin: id memory: (function argumentAt: 1) customAbi: 0.
		suspend := function appendBlock: 'suspend'.
		cleanup := function appendBlock: 'cleanup'.
		b
			switch: (b coroSuspend: nil final: false) default: suspend cases: { 0 -> cleanup. 1 -> cleanup };
			positionAtEnd: cleanup;
			coroFree: id frame: b coroFrame;
			br: suspend;
			positionAtEnd: suspend;
			coroEnd: nil unwind: false;
			ret: handle ].
	self run: 'opt' with: '-passes=coro-early,verify -S ' , (self write: module printIR to: 'input.ll') , ' -o lowered.ll'.
	lowered := (directory / 'lowered.ll') contents.
	self assert: (lowered includesSubstring: '@llvm.coro.begin.custom.abi(token %id.0, ptr %p1, i32 0)')
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineLoweringTest >> testDestroyBeforeTheEnd [

	self defineTracingAllocator.
	(self defineFunction: 'endless' returning: LLVMType ptr parameters: {  } do: [ :b :function |
		 | coroutine loop |
		 coroutine := LLVMCoroutine on: b.
		 coroutine beginAllocatingWith: 'allocate' sizeType: LLVMType i64.
		 loop := function appendBlock: 'loop'.
		 b
			 br: loop;
			 positionAtEnd: loop.
		 self print: 'step' on: b.
		 coroutine suspend.
		 b br: loop.
		 coroutine endFreeingWith: 'release' after: [ self print: 'cleanup' on: b ] ]) addAttribute: 'noinline'.
	self defineMain: [ :b |
		| handle |
		handle := b call: 'endless' returnType: LLVMType ptr args: {  }.
		b coroResume: handle.
		self print: 'destroy' on: b.
		b coroDestroy: handle.
		self print: 'end' on: b ].
	self assertOutput: 'alloc step step destroy cleanup free end'
]

{ #category : 'tests - elision' }
LLVMCoroutineLoweringTest >> testElideSafeCallPutsTheFrameIntoTheCaller [
	"Both print their allocations, and the inner one is destroyed before the outer one goes on."

	| passes |
	self defineTracingAllocator.
	self defineGenerator.
	self defineFunction: 'outer' returning: LLVMType ptr parameters: {  } do: [ :b |
		| coroutine inner |
		self
			should: [ b callElideSafe: 'generator' args: { LLVMValue i32: 7 } ]
			raise: Error
			whoseDescriptionIncludes: 'function outer is no coroutine'
			description: 'refused outside of a coroutine'.
		coroutine := LLVMCoroutine on: b.
		coroutine beginAllocatingWith: 'allocate' sizeType: LLVMType i64.
		inner := b callElideSafe: 'generator' args: { LLVMValue i32: 7 }.
		coroutine suspend.
		b coroResume: inner.
		self print: (b load: LLVMType i32 from: (b coroPromise: inner align: 4) align: 4) on: b.
		b coroDestroy: inner.
		coroutine
			finalSuspend;
			endFreeingWith: 'release' ].
	self defineMain: [ :b |
		| handle |
		handle := b call: 'outer' returnType: LLVMType ptr args: {  }.
		b
			coroResume: handle;
			coroDestroy: handle ].
	self assert: (module printIR includesSubstring: '= call ptr @generator(i32 7) coro_elide_safe').
	passes := 'coro-early,cgscc(coro-split%1),coro-cleanup'.
	self assert: (self outputWithPasses: (passes copyReplaceAll: '%1' with: '')) equals: 'alloc alloc 1 free free'.
	self assert: (self outputWithPasses: (passes copyReplaceAll: '%1' with: ',coro-annotation-elide')) equals: 'alloc 1 free'
]

{ #category : 'tests - documentation' }
LLVMCoroutineLoweringTest >> testExampleOfTheClassComment [

	| parts |
	parts := LLVMCoroutine comment splitOn: '```'.
	self assert: (parts size = 3 and: [ parts second beginsWith: 'smalltalk' ]) description: 'No example in the comment'.
	module := LLVMCoroutine compiler evaluate: (parts second allButFirst: 'smalltalk' size).
	self assertOutput: 'hi'
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineLoweringTest >> testFinalSuspendGoesOnWithAnotherCoroutine [
	"The producer is done for the consumer, and not before its last transfer."

	self defineSwap.
	self defineFunction: 'producer' returning: LLVMType ptr parameters: { LLVMType ptr } do: [ :b :function |
		| coroutine swap |
		coroutine := LLVMCoroutine on: b.
		swap := self swap: coroutine in: (function argumentAt: 1) on: b.
		coroutine
			beginAllocatingWith: 'malloc' sizeType: LLVMType i64;
			suspend.
		self print: 'first' on: b.
		coroutine suspendAfterSave: swap.
		self print: 'last' on: b.
		coroutine
			finalSuspendAfterSave: swap;
			endFreeingWith: 'free' ].
	self defineFunction: 'consumer' returning: LLVMType ptr parameters: { LLVMType ptr } do: [ :b :function |
		| coroutine cell printDone |
		cell := function argumentAt: 1.
		coroutine := LLVMCoroutine on: b.
		printDone := [
		             self print: (b zext: (b coroDone: (b load: LLVMType ptr from: cell align: 8)) to: LLVMType i32) on: b ].
		coroutine
			beginAllocatingWith: 'malloc' sizeType: LLVMType i64;
			suspend.
		printDone value.
		coroutine suspendAfterSave: (self swap: coroutine in: cell on: b).
		printDone value.
		coroutine
			finalSuspend;
			endFreeingWith: 'free' ].
	self defineMain: [ :b |
		| cell producer consumer |
		cell := b alloca: LLVMType ptr name: 'cell' align: 8.
		producer := b call: 'producer' returnType: LLVMType ptr args: { cell }.
		consumer := b call: 'consumer' returnType: LLVMType ptr args: { cell }.
		b
			store: consumer to: cell align: 8;
			coroResume: producer;
			coroDestroy: producer;
			coroDestroy: consumer.
		self print: 'end' on: b ].
	self assertOutput: 'first 0 last 1 end'
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineLoweringTest >> testFrameAlignment [
	"The frame holds a variable with an alignment of 64, so the coroutine asks for its alignment."

	self defineFunction: 'aligned' returning: LLVMType ptr parameters: {  } do: [ :b :function |
		| id variable size handle suspend resume cleanup |
		id := b coroIdAlign: 0 promise: nil.
		variable := b alloca: LLVMType i32 name: 'variable' align: 64.
		size := b coroSize: LLVMType i64.
		self print: (b coroAlign: LLVMType i32) on: b.
		module declareFunction: 'aligned_alloc' returnType: LLVMType ptr paramTypes: { LLVMType i64. LLVMType i64 }.
		handle := b
			          coroBegin: id
			          memory: (b call: 'aligned_alloc' returnType: LLVMType ptr args: { b coroAlign: LLVMType i64. size }).
		b store: (LLVMValue i32: 42) to: variable align: 64.
		suspend := function appendBlock: 'suspend'.
		resume := function appendBlock: 'resume'.
		cleanup := function appendBlock: 'cleanup'.
		b
			switch: (b coroSuspend: nil final: false) default: suspend cases: { 0 -> resume. 1 -> cleanup };
			positionAtEnd: resume.
		self print: (b load: LLVMType i32 from: variable align: 64) on: b.
		b
			br: cleanup;
			positionAtEnd: cleanup;
			coroFree: id frame: handle;
			br: suspend;
			positionAtEnd: suspend;
			coroEnd: handle unwind: false;
			ret: handle ].
	self defineMain: [ :b | b coroResume: (b call: 'aligned' returnType: LLVMType ptr args: {  }) ].
	"Optimized, LLVM keeps the constant out of the frame."
	self assertOutput: '64 42' optimized: self pointerSize printString , ' 42'
]

{ #category : 'tests - elision' }
LLVMCoroutineLoweringTest >> testFrameElidedWhenTheCoroutineEndsByItself [
	"Without a final suspend the second part runs into the cleanup."

	self defineTracingAllocator.
	self defineFunction: 'twice' returning: LLVMType ptr parameters: { LLVMType i32 } do: [ :b :function |
		| coroutine |
		coroutine := LLVMCoroutine on: b.
		coroutine beginAllocatingWith: 'allocate' sizeType: LLVMType i64.
		self print: 'first' on: b.
		coroutine suspend.
		self print: (function argumentAt: 1) on: b.
		b br: coroutine cleanupBlock.
		coroutine endFreeingWith: 'release' ].
	self defineMain: [ :b |
		b coroResume: (b call: 'twice' returnType: LLVMType ptr args: { LLVMValue i32: 2 }).
		self print: 'end' on: b ].
	self assertOutput: 'alloc first 2 free end' optimized: 'first 2 end'
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineLoweringTest >> testGeneratorIsSplit [

	| lowered |
	self defineGenerator.
	lowered := self lower: module printIR.
	#( 'resume' 'destroy' 'cleanup' ) do: [ :each |
		self assert: (lowered includesSubstring: 'define internal void @generator.' , each , '(ptr ') description: [ each ] ]
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineLoweringTest >> testGeneratorRuns [

	self defineTracingAllocator.
	self defineGenerator.
	self defineMain: [ :b |
		| handle value |
		value := [ self print: (b load: LLVMType i32 from: (b coroPromise: handle align: 4) align: 4) on: b ].
		handle := b call: 'generator' returnType: LLVMType ptr args: { LLVMValue i32: 3 }.
		value value.
		2 timesRepeat: [
			b coroResume: handle.
			value value ].
		self print: (b zext: (b coroDone: handle) to: LLVMType i32) on: b.
		b coroResume: handle.
		self print: (b zext: (b coroDone: handle) to: LLVMType i32) on: b.
		b coroDestroy: handle.
		self print: 'end' on: b ].
	"default<O2> sees the whole life of the coroutine and puts its frame on the stack of main."
	self assertOutput: 'alloc 0 1 2 0 1 free end' optimized: '0 1 2 0 1 end'
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineLoweringTest >> testNoopFrameRampAndSubfunction [

	self defineFunction: 'co' returning: LLVMType ptr parameters: {  } do: [ :b |
		| coroutine promise |
		coroutine := LLVMCoroutine on: b.
		promise := coroutine promise: LLVMType ptr align: 8.
		coroutine beginAllocatingWith: 'malloc' sizeType: LLVMType i64.
		b store: b coroFrame to: promise align: 8.
		self print: (b zext: b coroIsInRamp to: LLVMType i32) on: b.
		coroutine suspend.
		self print: (b zext: b coroIsInRamp to: LLVMType i32) on: b.
		coroutine
			finalSuspend;
			endFreeingWith: 'free' after: [ self print: 'cleanup' on: b ] ].
	self defineMain: [ :b |
		| handle promise isSame same call |
		b
			coroResume: b coroNoop;
			coroDestroy: b coroNoop.
		handle := b call: 'co' returnType: LLVMType ptr args: {  }.
		promise := b coroPromise: handle align: 8.
		isSame := [ :pointer |
		          same := b icmp: #eq lhs: pointer rhs: handle.
		          self print: (b zext: same to: LLVMType i32) on: b ].
		isSame value: (b load: LLVMType ptr from: promise align: 8).
		isSame value: (b coroHandleFromPromise: promise align: 8).
		call := [ :index |
		        b
			        callIndirect: (b coroSubfunctionAddress: handle index: index)
			        returnType: LLVMType void
			        paramTypes: { LLVMType ptr }
			        args: { handle } ].
		call
			value: 0;
			value: 1.
		self print: 'end' on: b ].
	self assertOutput: '1 1 1 0 cleanup end'
]

{ #category : 'tests - attributes' }
LLVMCoroutineLoweringTest >> testOnlyDestroyWhenComplete [

	| define cleanups |
	define := [ :name :isMarked |
	          self defineFunction: name returning: LLVMType ptr parameters: {  } do: [ :b :function |
		          | coroutine early resume |
		          coroutine := LLVMCoroutine on: b.
		          isMarked ifTrue: [ coroutine destroyOnlyWhenComplete ].
		          coroutine beginAllocatingWith: 'malloc' sizeType: LLVMType i64.
		          early := function appendBlock: 'early'.
		          resume := function appendBlock: 'resume'.
		          b
			          switch: (b coroSuspend: nil final: false)
			          default: coroutine suspendBlock
			          cases: { 0 -> resume. 1 -> early };
			          positionAtEnd: early.
		          self print: 'early' on: b.
		          b
			          br: coroutine cleanupBlock;
			          positionAtEnd: resume.
		          coroutine
			          finalSuspend;
			          endFreeingWith: 'free' ] ].
	define value: 'marked' value: true.
	define value: 'plain' value: false.
	self deny: ((module functions detect: [ :each | each name = 'plain' ]) hasAttribute: 'coro_only_destroy_when_complete').
	cleanups := (self lower: module printIR) lines.
	cleanups := #( 'marked' 'plain' ) collect: [ :name |
		            | start |
		            start := cleanups findFirst: [ :each | each includesSubstring: '@' , name , '.destroy(ptr' ].
		            ((cleanups allButFirst: start) copyUpTo: '}') anySatisfy: [ :each | each includesSubstring: '@printf' ] ].
	self assert: cleanups equals: #( false true )
]

{ #category : 'tests - pipelines' }
LLVMCoroutineLoweringTest >> testPipelinesOfTheBuildsLowerCoroutines [

	| input |
	self defineTracingAllocator.
	self defineGenerator.
	input := self write: module printIR to: 'input.ll'.
	#( 'default<O0>' 'default<O1>' 'default<O2>' 'default<O3>' 'thinlto-pre-link<O3>,thinlto<O3>' ) do: [ :passes |
		| lowered |
		self run: 'opt' with: '-passes="' , passes , '" -S ' , input , ' -o lowered.ll'.
		lowered := (directory / 'lowered.ll') contents.
		self
			assert: ((lowered includesSubstring: '@generator.resume(') and: [
					 (lowered lines anySatisfy: [ :each |
						  (each includesSubstring: 'call ') and: [ each includesSubstring: '@llvm.coro.' ] ]) not ])
			description: 'Calls of llvm.coro left by ' , passes ]
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineLoweringTest >> testPromiseWithALargeAlignment [
	"Main cannot look into the coroutine, so it computes the remainder from the address that the allocator gave. There are
	two coroutines because one alone can be aligned by chance."

	| co |
	co := self defineFunction: 'aligned' returning: LLVMType ptr parameters: { LLVMType i32 } do: [ :b :function |
		      | coroutine promise |
		      coroutine := LLVMCoroutine on: b.
		      promise := coroutine promise: LLVMType i32 align: 64.
		      coroutine beginAllocatingAlignedWith: 'aligned_alloc' sizeType: LLVMType i64.
		      b store: (function argumentAt: 1) to: promise align: 64.
		      coroutine suspend.
		      b store: (b add: (function argumentAt: 1) and: (LLVMValue i32: 1)) to: promise align: 64.
		      coroutine
			      finalSuspend;
			      endFreeingWith: 'free' ].
	co addAttribute: 'noinline'.
	self defineMain: [ :b |
		| handles promises |
		handles := #( 3 5 ) collect: [ :each | b call: 'aligned' returnType: LLVMType ptr args: { LLVMValue i32: each } ].
		promises := handles collect: [ :each | b coroPromise: each align: 64 ].
		promises do: [ :each |
			| address |
			address := b ptrToInt: each type: LLVMType i64.
			self print: (b trunc: (b and: address and: (LLVMValue i64: 63)) to: LLVMType i32) on: b ].
		handles with: promises do: [ :handle :promise |
			self print: (b load: LLVMType i32 from: promise align: 64) on: b.
			b coroResume: handle.
			self print: (b load: LLVMType i32 from: promise align: 64) on: b.
			b coroDestroy: handle ] ].
	self assertOutput: '0 0 3 4 5 6'
]

{ #category : 'tests - returned continuation' }
LLVMCoroutineLoweringTest >> testRetconGeneratorRuns [

	| pair types |
	pair := LLVMType struct: { LLVMType ptr. LLVMType i32 }.
	types := { LLVMType ptr. LLVMType i1. LLVMType i32 }.
	self defineTracingAllocator.
	module declareFunction: 'proto' returnType: pair paramTypes: types.
	"Yields the sum of the numbers so far, which it keeps in memory of its own."
	self defineFunction: 'adder' returning: pair parameters: { LLVMType ptr. LLVMType i64. LLVMType i32 } do: [ :b :function |
		| id handle token sum loop resumed unwind next current |
		id := b
			      coroIdRetcon: (function argumentAt: 1)
			      align: 8
			      prototype: 'proto'
			      allocator: 'allocate'
			      deallocator: 'release'
			      size: 8.
		handle := b coroBegin: id memory: nil.
		token := b coroAllocaAlloc: (function argumentAt: 2) align: 8.
		sum := b coroAllocaGet: token.
		b store: (function argumentAt: 3) to: sum align: 4.
		loop := function appendBlock: 'loop'.
		next := function appendBlock: 'next'.
		unwind := function appendBlock: 'unwind'.
		b
			br: loop;
			positionAtEnd: loop.
		current := b load: LLVMType i32 from: sum align: 4.
		resumed := b coroSuspendRetcon: { current }.
		b
			condBr: (b extractValue: resumed index: 0) then: unwind else: next;
			positionAtEnd: next;
			store: (b add: current and: (b extractValue: resumed index: 1)) to: sum align: 4;
			br: loop;
			positionAtEnd: unwind.
		self print: 'unwind' on: b.
		b
			coroAllocaFree: token;
			coroEnd: handle unwind: false;
			unreachable ].
	self defineMain: [ :b |
		| buffer answer |
		buffer := b alloca: LLVMType i64 name: 'buffer' align: 8.
		answer := b
			          callIndirect: (b coroPrepareRetcon: 'adder')
			          returnType: pair
			          paramTypes: { LLVMType ptr. LLVMType i64. LLVMType i32 }
			          args: { buffer. LLVMValue i64: 16. LLVMValue i32: 1 }.
		self print: (b extractValue: answer index: 1) on: b.
		#( 10 100 ) do: [ :each |
			answer := b
				          callIndirect: (b extractValue: answer index: 0)
				          returnType: pair
				          paramTypes: types
				          args: { buffer. LLVMValue i1: false. LLVMValue i32: each }.
			self print: (b extractValue: answer index: 1) on: b ].
		answer := b
			          callIndirect: (b extractValue: answer index: 0)
			          returnType: pair
			          paramTypes: types
			          args: { buffer. LLVMValue i1: true. LLVMValue i32: 0 }.
		self print: (b zext: (b icmp: #eq lhs: (b extractValue: answer index: 0) rhs: LLVMValue nullPtr) to: LLVMType i32) on: b ].
	"With small pointers the frame can fit into the buffer, and only the alloca is allocated."
	self
		assertOutput: (self pointerSize = 8
				 ifTrue: [ 'alloc alloc 1 11 111 unwind free free 1' ]
				 ifFalse: [ 'alloc 1 11 111 unwind free 1' ])
		optimized: 'alloc alloc 1 11 111 unwind free free 1'
]

{ #category : 'tests - returned continuation' }
LLVMCoroutineLoweringTest >> testRetconOnceRuns [

	| pair types |
	pair := LLVMType struct: { LLVMType ptr. LLVMType ptr }.
	types := { LLVMType ptr. LLVMType i1 }.
	self defineTracingAllocator.
	module declareFunction: 'proto' returnType: LLVMType i32 paramTypes: types.
	"Lends its caller the address of a variable, and answers twice the value that it finds there afterwards."
	self defineFunction: 'lender' returning: pair parameters: { LLVMType ptr } do: [ :b :function |
		| id handle variable value |
		variable := b alloca: LLVMType i32 name: 'variable' align: 4.
		id := b
			      coroIdRetconOnce: (function argumentAt: 1)
			      align: 8
			      prototype: 'proto'
			      allocator: 'allocate'
			      deallocator: 'release'
			      size: 32.
		handle := b coroBegin: id memory: nil.
		b
			store: (LLVMValue i32: 5) to: variable align: 4;
			coroSuspendRetcon: { variable }.
		value := b load: LLVMType i32 from: variable align: 4.
		b
			coroEnd: handle results: (b coroEndResults: { b add: value and: value });
			unreachable ].
	self defineMain: [ :b |
		| buffer answer variable |
		buffer := b alloca: (LLVMType array: 4 of: LLVMType i64) name: 'buffer' align: 8.
		answer := b callIndirect: (b coroPrepareRetcon: 'lender') returnType: pair paramTypes: { LLVMType ptr } args: { buffer }.
		variable := b extractValue: answer index: 1.
		self print: (b load: LLVMType i32 from: variable align: 4) on: b.
		b store: (LLVMValue i32: 21) to: variable align: 4.
		self
			print: (b
					 callIndirect: (b extractValue: answer index: 0)
					 returnType: LLVMType i32
					 paramTypes: types
					 args: { buffer. LLVMValue i1: false })
			on: b ].
	"The frame fits into the buffer, so nothing is allocated."
	self assertOutput: '5 42'
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineLoweringTest >> testSymmetricTransferDoesNotGrowTheStack [

	self defineSwap.
	self defineFunction: 'player' returning: LLVMType ptr parameters: { LLVMType ptr } do: [ :b :function |
		| coroutine counter loop body done count |
		coroutine := LLVMCoroutine on: b.
		counter := b alloca: LLVMType i32 name: 'counter' align: 4.
		coroutine beginAllocatingWith: 'malloc' sizeType: LLVMType i64.
		b store: (LLVMValue i32: 0) to: counter align: 4.
		coroutine suspend.
		loop := function appendBlock: 'loop'.
		body := function appendBlock: 'body'.
		done := function appendBlock: 'done'.
		b
			br: loop;
			positionAtEnd: loop.
		count := b load: LLVMType i32 from: counter align: 4.
		b
			condBr: (b icmp: #slt lhs: count rhs: (LLVMValue i32: 500000)) then: body else: done;
			positionAtEnd: body;
			store: (b add: count and: (LLVMValue i32: 1)) to: counter align: 4.
		coroutine suspendAfterSave: (self swap: coroutine in: (function argumentAt: 1) on: b).
		b
			br: loop;
			positionAtEnd: done.
		self print: count on: b.
		coroutine
			finalSuspend;
			endFreeingWith: 'free' ].
	self defineMain: [ :b |
		| cell first second |
		cell := b alloca: LLVMType ptr name: 'cell' align: 8.
		first := b call: 'player' returnType: LLVMType ptr args: { cell }.
		second := b call: 'player' returnType: LLVMType ptr args: { cell }.
		b
			store: second to: cell align: 8;
			coroResume: first;
			coroResume: second;
			coroDestroy: first;
			coroDestroy: second.
		self print: 'end' on: b ].
	self assertOutput: '500000 500000 end'
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineLoweringTest >> testUnwindingEndMarksTheCoroutineDone [
	"LLVMIRBuilder has no invoke, so the exit of the program stands for the exception that leaves the coroutine."

	self defineFunction: 'thrower' returning: LLVMType ptr parameters: { LLVMType i1 } do: [ :b :function |
		| coroutine unwind normal |
		coroutine := LLVMCoroutine on: b.
		coroutine beginAllocatingWith: 'malloc' sizeType: LLVMType i64.
		unwind := function appendBlock: 'unwind'.
		normal := function appendBlock: 'normal'.
		coroutine suspend.
		b
			condBr: (function argumentAt: 1) then: unwind else: normal;
			positionAtEnd: unwind.
		self print: (b zext: (b coroDone: coroutine handle) to: LLVMType i32) on: b.
		b coroEnd: coroutine handle unwind: true.
		self print: (b zext: (b coroDone: coroutine handle) to: LLVMType i32) on: b.
		module declareFunction: 'exit' returnType: LLVMType void paramTypes: { LLVMType i32 }.
		b
			call: 'exit' returnType: LLVMType void args: { LLVMValue i32: 0 };
			unreachable;
			positionAtEnd: normal.
		coroutine
			finalSuspend;
			endFreeingWith: 'free' ].
	self defineMain: [ :b |
		b coroResume: (b call: 'thrower' returnType: LLVMType ptr args: { LLVMValue i1: true }).
		self print: 'not reached' on: b ].
	self assertOutput: '0 1'
]

{ #category : 'helpers - tools' }
LLVMCoroutineLoweringTest >> toolNamed: aToolName [
	"A path, or the environment variable LLVMIR_<TOOL>, then the PATH, then the LLVM in the home directory."

	| candidates |
	(aToolName includes: $/) ifTrue: [ ^ aToolName ].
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
