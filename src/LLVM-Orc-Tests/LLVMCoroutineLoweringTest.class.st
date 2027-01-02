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
		'toolchain'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'helpers - tools' }
LLVMCoroutineLoweringTest >> assertNoCoroutineCallsIn: irString after: passes [

	| left |
	left := irString lines select: [ :each | (each includesSubstring: 'call ') and: [ each includesSubstring: '@llvm.coro.' ] ].
	self assert: left isEmpty description: [ 'llvm.coro calls left by ' , passes , ': ' , left printString ]
]

{ #category : 'helpers - running' }
LLVMCoroutineLoweringTest >> assertOutput: aString [

	self assertOutput: aString optimized: aString
]

{ #category : 'helpers - running' }
LLVMCoroutineLoweringTest >> assertOutput: aString optimized: anotherString [
	"Lower the module with the coroutine passes alone and with a whole pipeline, link a native program of each, run it."

	{ toolchain coroutinePasses -> aString. 'default<O2>' -> anotherString } do: [ :each |
		| output |
		output := self outputWithPasses: each key.
		self assert: output = each value description: [
			'Expected ' , each value printString , ' with ' , each key , ', got ' , output printString ] ]
]

{ #category : 'helpers - running' }
LLVMCoroutineLoweringTest >> assertProgram: aModule prints: someLines [
	"The same lines with the coroutine passes alone and with a whole pipeline."

	module := aModule.
	{ toolchain coroutinePasses. 'default<O2>' } do: [ :passes | self assert: (self linesWithPasses: passes) equals: someLines ]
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

	^ module defineFunction: aName returnType: aType paramTypes: types do: aBlock
]

{ #category : 'helpers - modules' }
LLVMCoroutineLoweringTest >> defineGenerator [
	"ptr @generator(i32 n) yields 0 to n - 1 through its promise and then stops at its final suspend."

	^ self defineFunction: 'generator' returning: LLVMType ptr parameters: { LLVMType i32 } do: [ :b :function |
		  | coroutine counter value |
		  coroutine := LLVMCoroutine on: b.
		  coroutine promise: LLVMType i32 align: 4.
		  counter := b alloca: LLVMType i32 name: 'counter' align: 4.
		  coroutine beginAllocatingWith: 'allocate' sizeType: LLVMType i64.
		  b store: (LLVMValue i32: 0) to: counter align: 4.
		  b
			  while: [
				  value := b load: LLVMType i32 from: counter align: 4.
				  b icmp: #slt lhs: value rhs: (function argumentAt: 1) ]
			  do: [
				  coroutine yield: value.
				  b store: (b add: value and: (LLVMValue i32: 1)) to: counter align: 4 ].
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
LLVMCoroutineLoweringTest >> linesOf: aFunctionName in: irString [
	"Without the first line and the last."

	| lines start |
	lines := irString lines.
	start := lines findFirst: [ :each | (each beginsWith: 'define ') and: [ each includesSubstring: '@' , aFunctionName , '(' ] ].
	self assert: start > 0 description: 'No function ' , aFunctionName.
	^ (lines allButFirst: start) copyUpTo: '}'
]

{ #category : 'helpers - running' }
LLVMCoroutineLoweringTest >> linesWithPasses: passes [
	"The lines that the program prints."

	toolchain missingToolsToRun ifNotNil: [ :text | self skip: text ].
	^ (toolchain outputOf: module passes: passes) lines
]

{ #category : 'helpers - tools' }
LLVMCoroutineLoweringTest >> lowered [
	"The module after the coroutine passes, which leave no llvm.coro call."

	| lowered |
	lowered := self loweredWith: toolchain coroutinePasses.
	self assertNoCoroutineCallsIn: lowered after: toolchain coroutinePasses.
	^ lowered
]

{ #category : 'helpers - tools' }
LLVMCoroutineLoweringTest >> loweredWith: passes [

	^ toolchain lower: module passes: passes
]

{ #category : 'helpers - tools' }
LLVMCoroutineLoweringTest >> newToolchain [

	^ LLVMToolchain new
]

{ #category : 'helpers - running' }
LLVMCoroutineLoweringTest >> outputWithPasses: passes [
	"The lines that the program prints, separated by spaces."

	^ ' ' join: (self linesWithPasses: passes)
]

{ #category : 'helpers - modules' }
LLVMCoroutineLoweringTest >> print: aStringOrValue on: aBuilder [
	"Print a text, or an i32, or an i1 as 0 or 1."

	aStringOrValue isString
		ifTrue: [ aBuilder printLine: aStringOrValue ]
		ifFalse: [ aBuilder printLine: '%d' with: { aStringOrValue } ]
]

{ #category : 'helpers - running' }
LLVMCoroutineLoweringTest >> resultOfTheExampleIn: aClass [
	"The comment of the class has one piece of code."

	| parts |
	parts := aClass comment splitOn: '```'.
	self assert: (parts size = 3 and: [ parts second beginsWith: 'smalltalk' ]) description: 'No example in the comment'.
	^ aClass compiler evaluate: (parts second allButFirst: 'smalltalk' size)
]

{ #category : 'helpers - modules' }
LLVMCoroutineLoweringTest >> scriptsOfThePatterns [
	"The pragmas that give the methods an icon in the browser."

	^ (LLVMCoroutinePatterns class methods flatCollect: [ :each | each pragmas ]) select: [ :each | each selector = #script: ]
]

{ #category : 'running' }
LLVMCoroutineLoweringTest >> setUp [

	super setUp.
	module := LLVMModule named: 'coroutines'.
	toolchain := self newToolchain.
	toolchain missingTools ifNotNil: [ :text | self skip: text ]
]

{ #category : 'helpers - modules' }
LLVMCoroutineLoweringTest >> swap: aCoroutine in: cellValue on: aBuilder [
	"The code between a save and its suspend that goes on with the coroutine in the cell."

	^ [ aBuilder coroAwaitSuspendHandle: 'swap' awaiter: cellValue handle: aCoroutine handle ]
]

{ #category : 'running' }
LLVMCoroutineLoweringTest >> tearDown [

	toolchain ifNotNil: [ toolchain release ].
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
	resume := self linesOf: 'f.resume' in: self lowered.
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
	lowered := self loweredWith: toolchain coroutinePasses.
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
		self print: (b icmp: #ugt lhs: size rhs: (LLVMValue i32: 16)) on: b.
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
		call value: (b load: LLVMType ptr from: context align: 8) value: 7.
		module declareFunction: 'free' returnType: LLVMType void paramTypes: { LLVMType ptr }.
		b call: 'free' returnType: LLVMType void args: { context } ].
	self assertOutput: '1 5 parked 12 finish'
]

{ #category : 'tests - async' }
LLVMCoroutineLoweringTest >> testAsyncSizeReplaceCopiesTheFinalSize [

	| first second lowered size |
	first := module addAsyncFunctionPointerNamed: 'first' for: 'main' contextSize: 16.
	second := module addAsyncFunctionPointerNamed: 'second' for: 'main' contextSize: 48.
	self defineMain: [ :b | b coroAsyncSizeReplace: first from: second ].
	lowered := self lowered.
	size := [ :name |
	        (lowered lines detect: [ :each | each beginsWith: '@' , name , ' = ' ]) substrings: ' ' ].
	self assert: ((size value: 'first') last: 3) equals: #( 'i32' '48' '}>' ).
	self assert: ((size value: 'second') last: 3) equals: #( 'i32' '48' '}>' )
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineLoweringTest >> testAwaitSuspendVoidAndBool [

	self defineAsker.
	self defineMain: [ :b |
		| handles |
		handles := #( false true ) collect: [ :answer |
			           | handle |
			           handle := b call: 'asker' returnType: LLVMType ptr args: { LLVMValue i1: answer }.
			           b coroResume: handle.
			           self print: (b coroDone: handle) on: b.
			           handle ].
		b coroResume: handles last.
		self print: (b coroDone: handles last) on: b.
		handles do: [ :each | b coroDestroy: each ] ].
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
				b if: (b icmp: #ne lhs: inner rhs: LLVMValue nullPtr) then: [ b coroDestroy: inner ].
				self print: 'closed' on: b ] ].
	self defineMain: [ :b |
		| inner |
		inner := b call: 'owner' returnType: LLVMType ptr args: { LLVMValue nullPtr }.
		b coroDestroy: (b call: 'owner' returnType: LLVMType ptr args: { inner }).
		self print: 'end' on: b ].
	self assertOutput: 'closed closed end'
]

{ #category : 'tests - patterns' }
LLVMCoroutineLoweringTest >> testCommentNamesThePatterns [

	| names |
	names := self scriptsOfThePatterns collect: [ :each | '`' , each method selector , '`' ].
	self assert: (names reject: [ :each | LLVMCoroutinePatterns comment includesSubstring: each ]) asArray equals: #(  )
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
		self print: (b load: LLVMType i32 fromPromiseOf: handle align: 4) on: b.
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
	lowered := self loweredWith: 'coro-early,verify'.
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
		self print: (b load: LLVMType i32 fromPromiseOf: inner align: 4) on: b.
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

	module := self resultOfTheExampleIn: LLVMCoroutine.
	self assertOutput: 'hi'
]

{ #category : 'tests - patterns' }
LLVMCoroutineLoweringTest >> testExampleOfThePatterns [
	"It makes a program for this machine, in my subclass too."

	| native missing |
	native := LLVMToolchain new.
	missing := [ native missingToolsToRun ] ensure: [ native release ].
	missing ifNotNil: [ :text | self skip: text ].
	self
		assert: ((self resultOfTheExampleIn: LLVMCoroutinePatterns) lines first: 3)
		equals: #( 'main: call' 'generator: yield 0' 'main: got 0' )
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
		             self print: (b coroDone: (b load: LLVMType ptr from: cell align: 8)) on: b ].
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
		module
			declareFunction: 'aligned_alloc' returnType: LLVMType ptr paramTypes: { LLVMType i64. LLVMType i64 };
			declareFunction: 'free' returnType: LLVMType void paramTypes: { LLVMType ptr }.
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
			call: 'free' returnType: LLVMType void args: { b coroFree: id frame: handle };
			br: suspend;
			positionAtEnd: suspend;
			coroEnd: handle unwind: false;
			ret: handle ].
	self defineMain: [ :b | b coroResume: (b call: 'aligned' returnType: LLVMType ptr args: {  }) ].
	"Optimized, LLVM keeps the constant out of the frame."
	self assertOutput: '64 42' optimized: toolchain pointerSize printString , ' 42'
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
	lowered := self lowered.
	#( 'resume' 'destroy' 'cleanup' ) do: [ :each |
		self assert: (lowered includesSubstring: 'define internal void @generator.' , each , '(ptr ') description: [ each ] ]
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineLoweringTest >> testGeneratorRuns [

	self defineTracingAllocator.
	self defineGenerator.
	self defineMain: [ :b |
		| handle value |
		value := [ self print: (b load: LLVMType i32 fromPromiseOf: handle align: 4) on: b ].
		handle := b call: 'generator' returnType: LLVMType ptr args: { LLVMValue i32: 3 }.
		value value.
		2 timesRepeat: [
			b coroResume: handle.
			value value ].
		self print: (b coroDone: handle) on: b.
		b coroResume: handle.
		self print: (b coroDone: handle) on: b.
		b coroDestroy: handle.
		self print: 'end' on: b ].
	"default<O2> sees the whole life of the coroutine and puts its frame on the stack of main."
	self assertOutput: 'alloc 0 1 2 0 1 free end' optimized: '0 1 2 0 1 end'
]

{ #category : 'tests - lowering' }
LLVMCoroutineLoweringTest >> testLargestAlignmentOfAPromise [
	"The promise comes after the handle. With the next power of two LLVM puts it before the handle."

	| offsets |
	self defineFunction: 'there' returning: LLVMType ptr parameters: { LLVMType ptr } do: [ :b :function |
		b ret: (b coroPromise: (function argumentAt: 1) align: 1073741824) ].
	self defineFunction: 'back' returning: LLVMType ptr parameters: { LLVMType ptr } do: [ :b :function |
		b ret: (b coroHandleFromPromise: (function argumentAt: 1) align: 1073741824) ].
	offsets := #( 'there' 'back' ) collect: [ :each |
		           ((self linesOf: each in: self lowered) detect: [ :line | line includesSubstring: 'getelementptr' ]) substrings last ].
	self assert: offsets equals: #( '1073741824' '-1073741824' )
]

{ #category : 'tests - lowering' }
LLVMCoroutineLoweringTest >> testLargestAlignmentOfAnAllocaReachesLLVM [
	"With the next power of two the alloca has the alignment 1. The memory does not live across the suspend, so it stays an alloca."

	| types |
	types := { LLVMType ptr. LLVMType i1 }.
	self defineTracingAllocator.
	module
		declareFunction: 'proto' returnType: LLVMType ptr paramTypes: types;
		declareFunction: 'use' returnType: LLVMType void paramTypes: { LLVMType ptr }.
	self defineFunction: 'co' returning: LLVMType ptr parameters: { LLVMType ptr } do: [ :b :function |
		| id handle token |
		id := b
			      coroIdRetcon: (function argumentAt: 1)
			      align: 8
			      prototype: 'proto'
			      allocator: 'allocate'
			      deallocator: 'release'
			      size: 8.
		handle := b coroBegin: id memory: nil.
		token := b coroAllocaAlloc: (LLVMValue i64: 16) align: 2147483648.
		b
			call: 'use' returnType: LLVMType void args: { b coroAllocaGet: token };
			coroAllocaFree: token;
			coroSuspendRetcon: {  };
			coroEnd: handle unwind: false;
			unreachable ].
	self
		assert: ((self linesOf: 'co' in: self lowered) detect: [ :each | each includesSubstring: '= alloca ' ]) trimLeft
		equals: '%0 = alloca i8, i64 16, align 2147483648'
]

{ #category : 'tests - helpers' }
LLVMCoroutineLoweringTest >> testLinesOfAFunction [

	| text |
	text := String lf join: #( 'declare void @g()' 'define void @f.resume(ptr %0) {' '  ret void' '}' 'define ptr @f() {' 'entry:' '  ret ptr null' '}' ).
	self assert: (self linesOf: 'f' in: text) equals: #( 'entry:' '  ret ptr null' ).
	#( 'g' 'f.' ) do: [ :each |
		self
			should: [ self linesOf: each in: text ]
			raise: TestFailure
			whoseDescriptionIncludes: 'No function ' , each
			description: 'not found, and no error' ]
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineLoweringTest >> testNoopFrameRampAndSubfunction [

	self defineFunction: 'co' returning: LLVMType ptr parameters: {  } do: [ :b |
		| coroutine promise |
		coroutine := LLVMCoroutine on: b.
		promise := coroutine promise: LLVMType ptr align: 8.
		coroutine beginAllocatingWith: 'malloc' sizeType: LLVMType i64.
		b store: b coroFrame to: promise align: 8.
		self print: b coroIsInRamp on: b.
		coroutine suspend.
		self print: b coroIsInRamp on: b.
		coroutine
			finalSuspend;
			endFreeingWith: 'free' after: [ self print: 'cleanup' on: b ] ].
	self defineMain: [ :b |
		| handle promise isSame call |
		b
			coroResume: b coroNoop;
			coroDestroy: b coroNoop.
		handle := b call: 'co' returnType: LLVMType ptr args: {  }.
		promise := b coroPromise: handle align: 8.
		isSame := [ :pointer | self print: (b icmp: #eq lhs: pointer rhs: handle) on: b ].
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

	| define lowered cleanups |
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
	lowered := self lowered.
	cleanups := #( 'marked' 'plain' ) collect: [ :name |
		            (self linesOf: name , '.destroy' in: lowered) anySatisfy: [ :each | each includesSubstring: '@printf' ] ].
	self assert: cleanups equals: #( false true )
]

{ #category : 'tests - patterns' }
LLVMCoroutineLoweringTest >> testPatternAsyncAwait [

	self assertProgram: LLVMCoroutinePatterns asyncAwait prints: #(
		'main: open the page'
		'page: await 1'
		'fetch: ask for 1'
		'main: answer 10'
		'fetch: return 10'
		'fetch: close'
		'page: await 2'
		'fetch: ask for 2'
		'main: answer 20'
		'fetch: return 20'
		'fetch: close'
		'page: return 30'
		'main: got 30'
		'page: close' )
]

{ #category : 'tests - patterns' }
LLVMCoroutineLoweringTest >> testPatternAwaitsAnAnswerThatIsThere [
	"The tasks of asyncAwait with a fetch that never suspends, such as one with a cache."

	| patterns |
	patterns := LLVMCoroutinePatterns.
	patterns
		defineAwaitIn: module;
		defineAsync: 'fetch' in: module parameters: { LLVMType ptr. LLVMType i32 } do: [ :b :function :coroutine | function argumentAt: 2 ];
		definePageIn: module;
		mainIn: module do: [ :b |
			| page |
			page := b call: 'page' returnType: LLVMType ptr args: { LLVMValue nullPtr }.
			b
				printLine: 'main: got %d' with: { patterns resultOf: page on: b };
				coroDestroy: page ].
	self assertProgram: module prints: #(
		'page: await 1'
		'fetch: return 1'
		'fetch: close'
		'page: await 2'
		'fetch: return 2'
		'fetch: close'
		'page: return 3'
		'main: got 3'
		'page: close' )
]

{ #category : 'tests - patterns' }
LLVMCoroutineLoweringTest >> testPatternCooperativeScheduler [

	self assertProgram: LLVMCoroutinePatterns cooperativeScheduler prints: #(
		'main: run the queue'
		'main: resume task 1'
		'task 1: step 0'
		'main: resume task 2'
		'task 2: step 0'
		'main: resume task 3'
		'task 3: step 0'
		'main: resume task 1'
		'task 1: done'
		'task 1: close'
		'main: resume task 2'
		'task 2: step 1'
		'main: resume task 3'
		'task 3: step 1'
		'main: resume task 2'
		'task 2: step 2'
		'main: resume task 3'
		'task 3: done'
		'task 3: close'
		'main: resume task 2'
		'task 2: done'
		'task 2: close'
		'main: the queue is empty' )
]

{ #category : 'tests - patterns' }
LLVMCoroutineLoweringTest >> testPatternEarlyCancel [

	self assertProgram: LLVMCoroutinePatterns earlyCancel prints: #(
		'reader: open'
		'reader: read 0'
		'parser: pass 0'
		'main: got 0'
		'reader: read 1'
		'parser: pass 1'
		'main: got 1'
		'main: cancel'
		'parser: clean up'
		'reader: close' )
]

{ #category : 'tests - patterns' }
LLVMCoroutineLoweringTest >> testPatternGenerator [

	self assertProgram: LLVMCoroutinePatterns generator prints: #(
		'main: call'
		'generator: yield 0'
		'main: got 0'
		'generator: yield 1'
		'main: got 1'
		'generator: yield 4'
		'main: got 4'
		'generator: yield 9'
		'main: got 9'
		'generator: yield 16'
		'main: got 16'
		'generator: done'
		'main: destroy' )
]

{ #category : 'tests - patterns' }
LLVMCoroutineLoweringTest >> testPatternLazyPipeline [

	self assertProgram: LLVMCoroutinePatterns lazyPipeline prints: #(
		'numbers: yield 1'
		'odd: got 1'
		'squares: got 1'
		'main: got 1'
		'numbers: yield 2'
		'odd: got 2'
		'numbers: yield 3'
		'odd: got 3'
		'squares: got 3'
		'main: got 9'
		'numbers: yield 4'
		'odd: got 4'
		'numbers: yield 5'
		'odd: got 5'
		'squares: got 5'
		'main: got 25'
		'numbers: yield 6'
		'odd: got 6'
		'numbers: yield 7'
		'odd: got 7'
		'squares: got 7'
		'main: got 49'
		'main: enough'
		'numbers: close'
		'odd: close'
		'squares: close' )
]

{ #category : 'tests - patterns' }
LLVMCoroutineLoweringTest >> testPatternProducerAndConsumer [

	self assertProgram: LLVMCoroutinePatterns producerAndConsumer prints: #(
		'main: start the producer'
		'producer: put 0'
		'consumer: got 0'
		'producer: put 1'
		'consumer: got 1'
		'producer: put 2'
		'consumer: got 2'
		'producer: done'
		'consumer: done'
		'main: destroy both' )
]

{ #category : 'tests - patterns' }
LLVMCoroutineLoweringTest >> testPatternSameFringe [

	self assertProgram: LLVMCoroutinePatterns sameFringe prints: #(
		'left 1: visit 1'
		'left 0: pass 1'
		'right 2: visit 1'
		'right 1: pass 1'
		'right 0: pass 1'
		'main: both have 1'
		'left 1: close'
		'left 0: visit 2'
		'right 2: close'
		'right 1: visit 2'
		'right 0: pass 2'
		'main: both have 2'
		'left 1: visit 3'
		'left 0: pass 3'
		'right 1: close'
		'right 0: visit 9'
		'main: 3 is not 9'
		'left 1: close'
		'left 0: close'
		'right 0: close' )
]

{ #category : 'tests - patterns' }
LLVMCoroutineLoweringTest >> testPatternTreeWalk [

	self assertProgram: LLVMCoroutinePatterns treeWalk prints: #(
		'level 2: visit 1'
		'level 1: pass 1'
		'level 0: pass 1'
		'main: got 1'
		'level 2: close'
		'level 1: visit 2'
		'level 0: pass 2'
		'main: got 2'
		'level 1: close'
		'level 0: visit 3'
		'main: got 3'
		'level 1: visit 4'
		'level 0: pass 4'
		'main: got 4'
		'level 1: close'
		'level 0: close' )
]

{ #category : 'tests - patterns' }
LLVMCoroutineLoweringTest >> testPatternsAnswerValidModules [
	"The browser evaluates the script when the icon of the method is clicked."

	| scripts |
	scripts := self scriptsOfThePatterns.
	self deny: scripts isEmpty.
	self
		assert: (scripts collect: [ :each | each method selector ]) asArray sort
		equals: (LLVMCoroutinePatterns class selectorsInProtocol: #patterns) asArray sort.
	scripts do: [ :each |
		self assert: each arguments first equals: 'self ' , each method selector , ' inspect'.
		module := LLVMCoroutinePatterns perform: each method selector.
		self assert: module name equals: each method selector.
		self loweredWith: 'verify' ]
]

{ #category : 'tests - pipelines' }
LLVMCoroutineLoweringTest >> testPipelinesOfTheBuildsLowerCoroutines [

	self defineTracingAllocator.
	self defineGenerator.
	#( 'default<O0>' 'default<O1>' 'default<O2>' 'default<O3>' 'thinlto-pre-link<O3>,thinlto<O3>' ) do: [ :passes |
		| lowered |
		lowered := self loweredWith: passes.
		self assert: (lowered includesSubstring: '@generator.resume(') description: 'Not split by ' , passes.
		self assertNoCoroutineCallsIn: lowered after: passes ]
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
		      coroutine yield: (function argumentAt: 1).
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
		self print: (b icmp: #eq lhs: (b extractValue: answer index: 0) rhs: LLVMValue nullPtr) on: b ].
	"With small pointers the frame can fit into the buffer, and only the alloca is allocated."
	self
		assertOutput: (toolchain pointerSize = 8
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
		| coroutine counter count |
		coroutine := LLVMCoroutine on: b.
		counter := b alloca: LLVMType i32 name: 'counter' align: 4.
		coroutine beginAllocatingWith: 'malloc' sizeType: LLVMType i64.
		b store: (LLVMValue i32: 0) to: counter align: 4.
		coroutine suspend.
		b
			while: [
				count := b load: LLVMType i32 from: counter align: 4.
				b icmp: #slt lhs: count rhs: (LLVMValue i32: 500000) ]
			do: [
				b store: (b add: count and: (LLVMValue i32: 1)) to: counter align: 4.
				coroutine suspendAfterSave: (self swap: coroutine in: (function argumentAt: 1) on: b) ].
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
		self print: (b coroDone: coroutine handle) on: b.
		b coroEnd: coroutine handle unwind: true.
		self print: (b coroDone: coroutine handle) on: b.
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
