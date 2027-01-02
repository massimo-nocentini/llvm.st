"
I show what coroutines are good for. Each of my patterns is a complete program, short enough to read.

A coroutine is a function that can stop in the middle and go on later from the same place, with its variables as they were. The words that the patterns use:
- To *suspend* is to stop and return to whoever runs the coroutine. To *resume* is to let it go on.
- The variables that have to survive live in a *frame*. Its address, the *handle*, is what one needs to resume the coroutine.
- The *promise* is a variable in the frame that others can reach through the handle. Values come out of the coroutine there.
- At its *final suspend* a coroutine is done: it cannot be resumed any more. To *destroy* it, done or not, runs its cleanup and frees the frame.

The patterns, from simple to difficult:
- `generator`: a function that hands out many values, one at a time.
- `earlyCancel`: stop a coroutine in the middle, and give back what it holds.
- `lazyPipeline`: a source, a filter and a map, each with its own loop.
- `treeWalk`: go through a tree with plain recursion, and take the values as a sequence.
- `sameFringe`: compare two such walks, one value of each at a time.
- `producerAndConsumer`: two coroutines that go on with each other, with nobody in between.
- `cooperativeScheduler`: many tasks that take turns on one thread.
- `asyncAwait`: wait for an answer as if it were the result of a call.

Each pattern answers an `LLVMModule`. Its program prints lines of the form 'who: what', so the output shows how control moves. Click on the icon of a method to inspect the module, or run it:

```smalltalk
| toolchain |
toolchain := LLVMToolchain new.
[ toolchain outputOf: LLVMCoroutinePatterns generator passes: 'default<O2>' ] ensure: [ toolchain release ]
```
"
Class {
	#name : 'LLVMCoroutinePatterns',
	#superclass : 'Object',
	#category : 'LLVM-IR-Examples',
	#package : 'LLVM-IR',
	#tag : 'Examples'
}

{ #category : 'private' }
LLVMCoroutinePatterns class >> advance: index inQueue: queueValue on: b [
	"Add 1 to how many were taken, 0, or put, 1. Answer the address of the place for that handle."

	| count number |
	count := b gepStruct: self queueType ptr: queueValue indices: { 0. index }.
	number := b load: LLVMType i32 from: count align: 4.
	b store: (b add: number and: (LLVMValue i32: 1)) to: count align: 4.
	^ b gepStruct: self queueType ptr: queueValue indices: { 0. 2. (b and: number and: (LLVMValue i32: 3)) }
]

{ #category : 'patterns' }
LLVMCoroutinePatterns class >> asyncAwait [
	"Code that waits for answers from outside, written as if each call just returned its result. Use it for requests over the
	network, timers or user input: while a task waits, the thread is free, and no callback cuts the code into pieces.

	The task page needs two numbers. For each it calls the task fetch and awaits it. fetch leaves its handle and its
	question in the event loop, and suspends; then page leaves its own handle in the promise of fetch and suspends too. So
	control is back in main, which plays the event loop: it answers the question and resumes fetch. When fetch ends, it
	stores its result into its promise and goes on with the one who waits there, which is page. If fetch had the answer at
	once, page would not suspend at all.

	I print 'page: await 1', 'fetch: ask for 1', 'main: answer 10', 'fetch: return 10' and 'fetch: close', the same for 2,
	and at the end 'page: return 30', 'main: got 30' and 'page: close'. Nobody awaits page, so when it
	ends it goes on with coroNoop, a coroutine that does nothing.

	These are switched-resume coroutines, as in C++. The async ABI of Swift does the same in another way."

	<script: 'self asyncAwait inspect'>
	| module |
	module := LLVMModule named: 'asyncAwait'.
	self
		defineAwaitIn: module;
		defineFetchIn: module;
		definePageIn: module.
	self mainIn: module do: [ :b |
		| loop page |
		loop := b alloca: self pairType name: 'loop' align: 8.
		b printLine: 'main: open the page'.
		page := b call: 'page' returnType: LLVMType ptr args: { loop }.
		b
			while: [ self isNotDone: page on: b ]
			do: [
				| number answer |
				number := self numberIn: loop on: b.
				answer := b mul: (b load: LLVMType i32 from: number align: 4) and: (LLVMValue i32: 10).
				b
					printLine: 'main: answer %d' with: { answer };
					store: answer to: number align: 4;
					coroResume: (b load: LLVMType ptr from: (self waiterIn: loop on: b) align: 8) ].
		b
			printLine: 'main: got %d' with: { self resultOf: page on: b };
			coroDestroy: page ].
	^ module
]

{ #category : 'coroutines' }
LLVMCoroutinePatterns class >> await: task in: coroutine on: b [
	"Emit what 'await' means in other languages: unless the task is done already, the coroutine suspends until it is.
	Answer the result of the task, which is destroyed."

	| result |
	b if: (self isNotDone: task on: b) then: [
		coroutine suspendAfterSave: [ b coroAwaitSuspendVoid: 'wait' awaiter: (b coroPromise: task align: 8) handle: coroutine handle ] ].
	result := self resultOf: task on: b.
	b coroDestroy: task.
	^ result
]

{ #category : 'patterns' }
LLVMCoroutinePatterns class >> cooperativeScheduler [
	"Many tasks on one thread, which take turns by themselves. Use it for work that consists of many small steps, such as a
	server with thousands of connections: a suspended task costs only its frame, and as a task is never interrupted between
	two suspends, the tasks need no locks.

	A task works for a step, puts its own handle at the end of a queue and suspends. main is the scheduler: it takes the
	first handle from the queue and resumes it, until the queue is empty. A task that is done does not come back to the
	queue, and main destroys it.

	I print the steps of three tasks of 1, 3 and 2 steps, and before each step the choice of main: 'main: resume task 1',
	'task 1: step 0', 'main: resume task 2', 'task 2: step 0' and so on. Task 1 is the first with 'done' and 'close', while
	the other two go on in turns."

	<script: 'self cooperativeScheduler inspect'>
	| module |
	module := LLVMModule named: 'cooperativeScheduler'.
	self
		defineQueueIn: module;
		defineTaskIn: module.
	self mainIn: module do: [ :b |
		| queue |
		queue := b alloca: self queueType name: 'queue' align: 8.
		b store: (LLVMValue zeroInitializer: self queueType) to: queue align: 8.
		#( 1 3 2 ) doWithIndex: [ :steps :number |
			b call: 'task' returnType: LLVMType ptr args: { queue. LLVMValue i32: number. LLVMValue i32: steps } ].
		b printLine: 'main: run the queue'.
		b
			while: [ self isFilled: queue on: b ]
			do: [
				| task |
				task := b call: 'dequeue' returnType: LLVMType ptr args: { queue }.
				b
					printLine: 'main: resume task %d' with: { b load: LLVMType i32 fromPromiseOf: task align: 4 };
					coroResume: task;
					if: (b coroDone: task) then: [ b coroDestroy: task ] ].
		b printLine: 'main: the queue is empty' ].
	^ module
]

{ #category : 'private' }
LLVMCoroutinePatterns class >> count: counter on: b below: limitValue do: aBlock [
	"Emit a loop over the i32 from 0 up to the limit, which is not reached. The counter is an alloca made before the
	coroutine begins, and aBlock emits what to do with a value."

	| value |
	b store: (LLVMValue i32: 0) to: counter align: 4.
	b
		while: [
			value := b load: LLVMType i32 from: counter align: 4.
			b icmp: #slt lhs: value rhs: limitValue ]
		do: [
			aBlock value: value.
			b store: (b add: value and: (LLVMValue i32: 1)) to: counter align: 4 ]
]

{ #category : 'coroutines' }
LLVMCoroutinePatterns class >> defineAsync: aName in: module parameters: types do: aBlock [
	"Emit what an 'async' function is in other languages: a task, a coroutine that others can await. aBlock emits its work
	and answers the result, an i32. It gets the builder, the function and the coroutine. The promise is a pair: the one who
	awaits the task, which goes on when the task ends, and the result. At first that is coroNoop, a coroutine that does
	nothing, because the task may end before anyone awaits it."

	module defineFunction: aName returnType: LLVMType ptr paramTypes: types do: [ :b :function |
		| coroutine promise result |
		coroutine := LLVMCoroutine on: b.
		promise := coroutine promise: self pairType align: 8.
		coroutine beginAllocatingWith: 'malloc' sizeType: LLVMType i64.
		b store: b coroNoop to: (self waiterIn: promise on: b) align: 8.
		result := aBlock value: b value: function value: coroutine.
		b
			printLine: aName , ': return %d' with: { result };
			store: result to: (self numberIn: promise on: b) align: 4.
		coroutine
			finalSuspendAfterSave: [ b coroAwaitSuspendHandle: 'waiter' awaiter: promise handle: coroutine handle ];
			endFreeingWith: 'free' after: [ b printLine: aName , ': close' ] ]
]

{ #category : 'coroutines' }
LLVMCoroutinePatterns class >> defineAwaitIn: module [
	"Emit the functions that run when a coroutine suspends: void wait(ptr pair, ptr handle) leaves the coroutine in a pair,
	and ptr waiter(ptr pair, ptr handle) answers the one that waits there, to go on with it."

	module defineFunction: 'wait' returnType: LLVMType void paramTypes: { LLVMType ptr. LLVMType ptr } do: [ :b :function |
		b
			store: (function argumentAt: 2) to: (self waiterIn: (function argumentAt: 1) on: b) align: 8;
			retVoid ].
	module defineFunction: 'waiter' returnType: LLVMType ptr paramTypes: { LLVMType ptr. LLVMType ptr } do: [ :b :function |
		b ret: (b load: LLVMType ptr from: (self waiterIn: (function argumentAt: 1) on: b) align: 8) ]
]

{ #category : 'coroutines' }
LLVMCoroutinePatterns class >> defineConsumerIn: module [
	"Emit the coroutine ptr consumer(ptr channel). The block transfer goes on with the producer."

	module defineFunction: 'consumer' returnType: LLVMType ptr paramTypes: { LLVMType ptr } do: [ :b :function |
		| coroutine value transfer |
		coroutine := LLVMCoroutine on: b.
		transfer := [ b coroAwaitSuspendHandle: 'swap' awaiter: (function argumentAt: 1) handle: coroutine handle ].
		coroutine
			beginAllocatingWith: 'malloc' sizeType: LLVMType i64;
			suspend.
		b
			while: [
				value := b load: LLVMType i32 from: (self numberIn: (function argumentAt: 1) on: b) align: 4.
				b icmp: #sge lhs: value rhs: (LLVMValue i32: 0) ]
			do: [
				b printLine: 'consumer: got %d' with: { value }.
				coroutine suspendAfterSave: transfer ].
		b printLine: 'consumer: done'.
		coroutine
			finalSuspend;
			endFreeingWith: 'free' ]
]

{ #category : 'coroutines' }
LLVMCoroutinePatterns class >> defineFetchIn: module [
	"Emit the task ptr fetch(ptr loop, i32 key), which asks the event loop and suspends until the answer is there."

	self defineAsync: 'fetch' in: module parameters: { LLVMType ptr. LLVMType i32 } do: [ :b :function :coroutine |
		| loop key number |
		loop := function argumentAt: 1.
		key := function argumentAt: 2.
		number := self numberIn: loop on: b.
		b
			printLine: 'fetch: ask for %d' with: { key };
			store: key to: number align: 4.
		coroutine suspendAfterSave: [ b coroAwaitSuspendVoid: 'wait' awaiter: loop handle: coroutine handle ].
		b load: LLVMType i32 from: number align: 4 ]
]

{ #category : 'coroutines' }
LLVMCoroutinePatterns class >> definePageIn: module [
	"Emit the task ptr page(ptr loop), which answers fetch(1) + fetch(2)."

	self defineAsync: 'page' in: module parameters: { LLVMType ptr } do: [ :b :function :coroutine |
		| fetch |
		fetch := [ :key |
		         b printLine: 'page: await %d' with: { key }.
		         self
			         await: (b call: 'fetch' returnType: LLVMType ptr args: { function argumentAt: 1. key })
			         in: coroutine
			         on: b ].
		b add: (fetch value: (LLVMValue i32: 1)) and: (fetch value: (LLVMValue i32: 2)) ]
]

{ #category : 'coroutines' }
LLVMCoroutinePatterns class >> defineParserIn: module [
	"Emit the coroutine ptr parser(), which passes on the values of a reader and destroys it in its cleanup."

	module defineFunction: 'parser' returnType: LLVMType ptr paramTypes: {  } do: [ :b |
		| coroutine reader |
		coroutine := LLVMCoroutine on: b.
		coroutine promise: LLVMType i32 align: 4.
		coroutine beginAllocatingWith: 'malloc' sizeType: LLVMType i64.
		reader := b call: 'reader' returnType: LLVMType ptr args: {  }.
		self valuesOf: reader on: b do: [ :value |
			b printLine: 'parser: pass %d' with: { value }.
			coroutine yield: value ].
		b printLine: 'parser: done'.
		coroutine
			finalSuspend;
			endFreeingWith: 'free' after: [
				b
					printLine: 'parser: clean up';
					coroDestroy: reader ] ]
]

{ #category : 'coroutines' }
LLVMCoroutinePatterns class >> defineProducerIn: module [
	"Emit the coroutine ptr producer(ptr channel). The block transfer goes on with the consumer."

	module defineFunction: 'producer' returnType: LLVMType ptr paramTypes: { LLVMType ptr } do: [ :b :function |
		| coroutine counter number transfer |
		number := self numberIn: (function argumentAt: 1) on: b.
		coroutine := LLVMCoroutine on: b.
		transfer := [ b coroAwaitSuspendHandle: 'swap' awaiter: (function argumentAt: 1) handle: coroutine handle ].
		counter := b alloca: LLVMType i32 name: 'counter' align: 4.
		coroutine
			beginAllocatingWith: 'malloc' sizeType: LLVMType i64;
			suspend.
		self count: counter on: b below: (LLVMValue i32: 3) do: [ :value |
			b
				printLine: 'producer: put %d' with: { value };
				store: value to: number align: 4.
			coroutine suspendAfterSave: transfer ].
		b
			printLine: 'producer: done';
			store: (LLVMValue i32: -1) to: number align: 4.
		coroutine
			finalSuspendAfterSave: transfer;
			endFreeingWith: 'free' ]
]

{ #category : 'coroutines' }
LLVMCoroutinePatterns class >> defineQueueIn: module [
	"Emit void enqueue(ptr queue, ptr handle) and ptr dequeue(ptr queue)."

	module defineFunction: 'enqueue' returnType: LLVMType void paramTypes: { LLVMType ptr. LLVMType ptr } do: [ :b :function |
		b
			store: (function argumentAt: 2) to: (self advance: 1 inQueue: (function argumentAt: 1) on: b) align: 4;
			retVoid ].
	module defineFunction: 'dequeue' returnType: LLVMType ptr paramTypes: { LLVMType ptr } do: [ :b :function |
		b ret: (b load: LLVMType ptr from: (self advance: 0 inQueue: (function argumentAt: 1) on: b) align: 4) ]
]

{ #category : 'coroutines' }
LLVMCoroutinePatterns class >> defineReaderIn: module [
	"Emit the coroutine ptr reader(), which yields 9 values if nobody destroys it before."

	module defineFunction: 'reader' returnType: LLVMType ptr paramTypes: {  } do: [ :b |
		| coroutine counter |
		coroutine := LLVMCoroutine on: b.
		coroutine promise: LLVMType i32 align: 4.
		counter := b alloca: LLVMType i32 name: 'counter' align: 4.
		coroutine beginAllocatingWith: 'malloc' sizeType: LLVMType i64.
		b printLine: 'reader: open'.
		self count: counter on: b below: (LLVMValue i32: 9) do: [ :value |
			b printLine: 'reader: read %d' with: { value }.
			coroutine yield: value ].
		b printLine: 'reader: done'.
		coroutine
			finalSuspend;
			endFreeingWith: 'free' after: [ b printLine: 'reader: close' ] ]
]

{ #category : 'coroutines' }
LLVMCoroutinePatterns class >> defineStage: aName in: module do: aBlock [
	"Emit a coroutine ptr (ptr source) that works on the values of another one. aBlock emits what to do with a value; it
	gets the builder, the coroutine, to yield: with, and the value. The source belongs to the stage, which destroys it."

	module defineFunction: aName returnType: LLVMType ptr paramTypes: { LLVMType ptr } do: [ :b :function |
		| coroutine source |
		source := function argumentAt: 1.
		coroutine := LLVMCoroutine on: b.
		coroutine promise: LLVMType i32 align: 4.
		coroutine beginAllocatingWith: 'malloc' sizeType: LLVMType i64.
		self valuesOf: source on: b do: [ :value |
			b printLine: aName , ': got %d' with: { value }.
			aBlock value: b value: coroutine value: value ].
		coroutine
			finalSuspend;
			endFreeingWith: 'free' after: [
				b
					coroDestroy: source;
					printLine: aName , ': close' ] ]
]

{ #category : 'coroutines' }
LLVMCoroutinePatterns class >> defineSwapIn: module [
	"Emit ptr swap(ptr channel, ptr handle), which runs when a coroutine suspends: it waits in the channel now, and the one
	that waited there goes on."

	module defineFunction: 'swap' returnType: LLVMType ptr paramTypes: { LLVMType ptr. LLVMType ptr } do: [ :b :function |
		| waiter next |
		waiter := self waiterIn: (function argumentAt: 1) on: b.
		next := b load: LLVMType ptr from: waiter align: 8.
		b
			store: (function argumentAt: 2) to: waiter align: 8;
			ret: next ]
]

{ #category : 'coroutines' }
LLVMCoroutinePatterns class >> defineTaskIn: module [
	"Emit the task ptr task(ptr queue, i32 number, i32 steps), which waits in the queue before each step and behind the
	last one. Its promise is its number."

	module defineFunction: 'task' returnType: LLVMType ptr paramTypes: { LLVMType ptr. LLVMType i32. LLVMType i32 } do: [ :b :function |
		| number coroutine promise counter enqueue |
		number := function argumentAt: 2.
		coroutine := LLVMCoroutine on: b.
		enqueue := [ b coroAwaitSuspendVoid: 'enqueue' awaiter: (function argumentAt: 1) handle: coroutine handle ].
		promise := coroutine promise: LLVMType i32 align: 4.
		counter := b alloca: LLVMType i32 name: 'counter' align: 4.
		coroutine beginAllocatingWith: 'malloc' sizeType: LLVMType i64.
		b store: number to: promise align: 4.
		coroutine suspendAfterSave: enqueue.
		self count: counter on: b below: (function argumentAt: 3) do: [ :step |
			b printLine: 'task %d: step %d' with: { number. step }.
			coroutine suspendAfterSave: enqueue ].
		b printLine: 'task %d: done' with: { number }.
		coroutine
			finalSuspend;
			endFreeingWith: 'free' after: [ b printLine: 'task %d: close' with: { number } ] ]
]

{ #category : 'coroutines' }
LLVMCoroutinePatterns class >> defineWalk: aName in: module [
	"Emit the coroutine ptr (ptr node, i32 level), which yields the values of a tree from left to right. It calls itself for
	the two subtrees. The variable child holds the coroutine of the subtree where the walk is, or null, for the cleanup:
	who destroys a walk in the middle destroys all levels below it too."

	module defineFunction: aName returnType: LLVMType ptr paramTypes: { LLVMType ptr. LLVMType i32 } do: [ :b :function |
		| node level coroutine child walkSubtree value |
		node := function argumentAt: 1.
		level := function argumentAt: 2.
		coroutine := LLVMCoroutine on: b.
		coroutine promise: LLVMType i32 align: 4.
		child := b alloca: LLVMType ptr name: 'child' align: 8.
		coroutine beginAllocatingWith: 'malloc' sizeType: LLVMType i64.
		b store: LLVMValue nullPtr to: child align: 8.
		walkSubtree := [ :index |
		               | subtree |
		               subtree := b load: LLVMType ptr from: (self field: index ofNode: node on: b) align: 4.
		               b if: (b icmp: #ne lhs: subtree rhs: LLVMValue nullPtr) then: [
			               | walk |
			               walk := b call: aName returnType: LLVMType ptr args: { subtree. b add: level and: (LLVMValue i32: 1) }.
			               b store: walk to: child align: 8.
			               self valuesOf: walk on: b do: [ :each |
				               b printLine: aName , ' %d: pass %d' with: { level. each }.
				               coroutine yield: each ].
			               b
				               coroDestroy: walk;
				               store: LLVMValue nullPtr to: child align: 8 ] ].
		walkSubtree value: 0.
		value := b load: LLVMType i32 from: (self field: 1 ofNode: node on: b) align: 4.
		b printLine: aName , ' %d: visit %d' with: { level. value }.
		coroutine yield: value.
		walkSubtree value: 2.
		coroutine
			finalSuspend;
			endFreeingWith: 'free' after: [
				| walk |
				walk := b load: LLVMType ptr from: child align: 8.
				b if: (b icmp: #ne lhs: walk rhs: LLVMValue nullPtr) then: [ b coroDestroy: walk ].
				b printLine: aName , ' %d: close' with: { level } ] ]
]

{ #category : 'patterns' }
LLVMCoroutinePatterns class >> earlyCancel [
	"A coroutine can be stopped for good in the middle of its work, and still gives back what it holds. Use it when the
	consumer may lose interest: a search that found its match, a download that the user cancels.

	The parser is a coroutine that uses another one, the reader, which holds a file. main takes two values and destroys the
	parser. That does not go on behind the yield: of the parser. It jumps to the cleanup, the block of
	endFreeingWith:after:, which destroys the reader, and so the cleanup of the reader runs too.

	I print two values that go from the reader through the parser to main, then 'main: cancel', 'parser: clean up' and
	'reader: close'. 'reader: done' and 'parser: done' never appear."

	<script: 'self earlyCancel inspect'>
	| module |
	module := LLVMModule named: 'earlyCancel'.
	self
		defineReaderIn: module;
		defineParserIn: module.
	self mainIn: module do: [ :b |
		| parser |
		parser := b call: 'parser' returnType: LLVMType ptr args: {  }.
		self printValueOf: parser on: b.
		b coroResume: parser.
		self printValueOf: parser on: b.
		b
			printLine: 'main: cancel';
			coroDestroy: parser ].
	^ module
]

{ #category : 'private' }
LLVMCoroutinePatterns class >> field: index ofNode: nodeValue on: b [
	"The address of 0, the left subtree, 1, the value, or 2, the right subtree."

	^ b gepStruct: self nodeType ptr: nodeValue indices: { 0. index }
]

{ #category : 'patterns' }
LLVMCoroutinePatterns class >> generator [
	"A generator hands out many values, one at a time, and keeps its place in between. It gives a sequence without a list
	that holds all of it, and its loop is written as if it just printed the values.

	main calls the coroutine, which runs up to its first yield:. That stores a value into the promise and suspends, and main
	goes on. Each resume continues the loop up to the next value. After the last one the coroutine stays at its final
	suspend, coroDone: answers true, and main destroys it.

	I print 'generator: yield 4', 'main: got 4' and so on for the squares of 0 to 4: a value is made only when main asks."

	<script: 'self generator inspect'>
	| module |
	module := LLVMModule named: 'generator'.
	module defineFunction: 'generator' returnType: LLVMType ptr paramTypes: { LLVMType i32 } do: [ :b :function |
		| coroutine counter |
		coroutine := LLVMCoroutine on: b.
		coroutine promise: LLVMType i32 align: 4.
		counter := b alloca: LLVMType i32 name: 'counter' align: 4.
		coroutine beginAllocatingWith: 'malloc' sizeType: LLVMType i64.
		self count: counter on: b below: (function argumentAt: 1) do: [ :value |
			| square |
			square := b mul: value and: value.
			b printLine: 'generator: yield %d' with: { square }.
			coroutine yield: square ].
		b printLine: 'generator: done'.
		coroutine
			finalSuspend;
			endFreeingWith: 'free' ].
	self mainIn: module do: [ :b |
		| handle |
		b printLine: 'main: call'.
		handle := b call: 'generator' returnType: LLVMType ptr args: { LLVMValue i32: 5 }.
		self valuesOf: handle on: b do: [ :value | b printLine: 'main: got %d' with: { value } ].
		b
			printLine: 'main: destroy';
			coroDestroy: handle ].
	^ module
]

{ #category : 'private' }
LLVMCoroutinePatterns class >> isFilled: queueValue on: b [
	"An i1: more handles were put than taken."

	| counts |
	counts := #( 0 1 ) collect: [ :index |
		          b load: LLVMType i32 from: (b gepStruct: self queueType ptr: queueValue indices: { 0. index }) align: 4 ].
	^ b icmp: #ne lhs: counts first rhs: counts second
]

{ #category : 'private' }
LLVMCoroutinePatterns class >> isNotDone: handle on: b [
	"An i1: the coroutine has not reached its final suspend."

	^ b icmp: #eq lhs: (b coroDone: handle) rhs: (LLVMValue i1: false)
]

{ #category : 'patterns' }
LLVMCoroutinePatterns class >> lazyPipeline [
	"A pipeline of stages, each a coroutine that takes values from the one before it: here a source, a filter and a map. Use
	it to put together small steps that know nothing of each other. It is lazy: a call makes the first value, and after that
	a stage runs only when someone asks for the next one. So the source may be endless, and no list is made in between.

	main resumes only the last stage. squares needs a value and resumes odd, and odd resumes numbers. The value comes back
	the same way. When odd gets an even number it does not yield, but asks numbers again.

	I print how the values 1, 9, 25 and 49 get to main. An even number ends at odd, as in 'odd: got 2', and no number is made
	after 7. At the end main destroys squares, and every stage destroys the one before it."

	<script: 'self lazyPipeline inspect'>
	| module |
	module := LLVMModule named: 'lazyPipeline'.
	module defineFunction: 'numbers' returnType: LLVMType ptr paramTypes: {  } do: [ :b |
		| coroutine counter |
		coroutine := LLVMCoroutine on: b.
		coroutine promise: LLVMType i32 align: 4.
		counter := b alloca: LLVMType i32 name: 'counter' align: 4.
		coroutine beginAllocatingWith: 'malloc' sizeType: LLVMType i64.
		b store: (LLVMValue i32: 1) to: counter align: 4.
		b while: [ LLVMValue i1: true ] do: [
			| value |
			value := b load: LLVMType i32 from: counter align: 4.
			b printLine: 'numbers: yield %d' with: { value }.
			coroutine yield: value.
			b store: (b add: value and: (LLVMValue i32: 1)) to: counter align: 4 ].
		b unreachable.
		coroutine endFreeingWith: 'free' after: [ b printLine: 'numbers: close' ] ].
	self defineStage: 'odd' in: module do: [ :b :coroutine :value |
		b if: (b trunc: value to: LLVMType i1) then: [ coroutine yield: value ] ].
	self defineStage: 'squares' in: module do: [ :b :coroutine :value | coroutine yield: (b mul: value and: value) ].
	self mainIn: module do: [ :b |
		| numbers odd squares |
		numbers := b call: 'numbers' returnType: LLVMType ptr args: {  }.
		odd := b call: 'odd' returnType: LLVMType ptr args: { numbers }.
		squares := b call: 'squares' returnType: LLVMType ptr args: { odd }.
		self printValueOf: squares on: b.
		3 timesRepeat: [
			b coroResume: squares.
			self printValueOf: squares on: b ].
		b
			printLine: 'main: enough';
			coroDestroy: squares ].
	^ module
]

{ #category : 'private' }
LLVMCoroutinePatterns class >> mainIn: module do: aBlock [
	"Emit the function that the system calls. aBlock gets its builder."

	module defineFunction: 'main' returnType: LLVMType i32 paramTypes: {  } do: [ :b |
		aBlock value: b.
		b ret: (LLVMValue i32: 0) ]
]

{ #category : 'private' }
LLVMCoroutinePatterns class >> nodeType [

	^ LLVMType struct: { LLVMType ptr. LLVMType i32. LLVMType ptr }
]

{ #category : 'private' }
LLVMCoroutinePatterns class >> numberIn: pairValue on: b [
	"The address of the number in a pairType."

	^ b gepStruct: self pairType ptr: pairValue indices: #( 0 1 )
]

{ #category : 'private' }
LLVMCoroutinePatterns class >> pairType [
	"What two coroutines share: the handle of the one that waits, and a number that goes from one to the other."

	^ LLVMType struct: { LLVMType ptr. LLVMType i32 }
]

{ #category : 'private' }
LLVMCoroutinePatterns class >> printValueOf: handle on: b [
	"Main takes one value."

	b printLine: 'main: got %d' with: { b load: LLVMType i32 fromPromiseOf: handle align: 4 }
]

{ #category : 'patterns' }
LLVMCoroutinePatterns class >> producerAndConsumer [
	"Two coroutines that work in turns. Each is written as if it were the main program, and none calls the other. Use it
	between two parts that both want to have the loop, such as a reader of packets and a writer of files.

	They share a channel, which holds a number and the one who waits. The producer puts a number there, suspends, and at the
	same moment the consumer goes on. This is a symmetric transfer: the function swap leaves the coroutine that suspends in
	the channel and answers the one that waited, and LLVM jumps there. That is a jump and not a call, so the stack does not
	grow, however many numbers there are. WebAssembly needs the feature tail-call for it.

	I print 'producer: put 0', 'consumer: got 0' and so on. main only starts the producer, and is back when the consumer
	ends. The producer ends with a transfer too, after it put -1, which tells the consumer that there is no more."

	<script: 'self producerAndConsumer inspect'>
	| module |
	module := LLVMModule named: 'producerAndConsumer'.
	self
		defineSwapIn: module;
		defineProducerIn: module;
		defineConsumerIn: module.
	self mainIn: module do: [ :b |
		| channel producer consumer |
		channel := b alloca: self pairType name: 'channel' align: 8.
		producer := b call: 'producer' returnType: LLVMType ptr args: { channel }.
		consumer := b call: 'consumer' returnType: LLVMType ptr args: { channel }.
		b
			store: consumer to: (self waiterIn: channel on: b) align: 8;
			printLine: 'main: start the producer';
			coroResume: producer;
			printLine: 'main: destroy both';
			coroDestroy: producer;
			coroDestroy: consumer ].
	^ module
]

{ #category : 'private' }
LLVMCoroutinePatterns class >> queueType [
	"How many handles were taken, how many were put, and places for 4 of them, which are used again and again."

	^ LLVMType struct: { LLVMType i32. LLVMType i32. (LLVMType array: 4 of: LLVMType ptr) }
]

{ #category : 'private' }
LLVMCoroutinePatterns class >> resultOf: task on: b [
	"The number in the promise of a task that is done."

	^ b load: LLVMType i32 from: (self numberIn: (b coroPromise: task align: 8) on: b) align: 4
]

{ #category : 'patterns' }
LLVMCoroutinePatterns class >> sameFringe [
	"Do two trees of different shape have the same values in the same order? This is the classic question that coroutines
	answer well: both walks run side by side, one value of each at a time, and stop at the first difference. Without them one
	makes two complete lists first. Use it to compare or merge any two sequences.

	Left and right are walks as in treeWalk, each with its own levels. main takes a value from both, compares them, and
	resumes both as long as they are equal.

	The trees are   2           9
	              1   3       2   4
	                    4   1
	and I print how both walks find 1, then 2, and then 'main: 3 is not 9'. main destroys them in the middle, so nobody
	visits the 4. These trees do differ; for any two trees main would have to ask coroDone: as well."

	<script: 'self sameFringe inspect'>
	| module |
	module := LLVMModule named: 'sameFringe'.
	self
		defineWalk: 'left' in: module;
		defineWalk: 'right' in: module.
	self mainIn: module do: [ :b |
		| left right values |
		left := self walk: 'left' tree: #( 1 2 #( nil 3 4 ) ) on: b.
		right := self walk: 'right' tree: #( #( 1 2 nil ) 9 4 ) on: b.
		b
			while: [
				values := { left. right } collect: [ :each | b load: LLVMType i32 fromPromiseOf: each align: 4 ].
				b icmp: #eq lhs: values first rhs: values second ]
			do: [
				b
					printLine: 'main: both have %d' with: { values first };
					coroResume: left;
					coroResume: right ].
		b
			printLine: 'main: %d is not %d' with: values;
			coroDestroy: left;
			coroDestroy: right ].
	^ module
]

{ #category : 'private' }
LLVMCoroutinePatterns class >> tree: aLiteral on: b [
	"Build the tree in the stack frame of the function and answer the address of its root. aLiteral is #( left value right ),
	just the value for a leaf, or nil where there is no subtree."

	| node |
	aLiteral ifNil: [ ^ LLVMValue nullPtr ].
	aLiteral isInteger ifTrue: [ ^ self tree: { nil. aLiteral. nil } on: b ].
	node := b alloca: self nodeType name: 'node' align: 8.
	b
		store: (self tree: aLiteral first on: b) to: (self field: 0 ofNode: node on: b) align: 4;
		store: (LLVMValue i32: aLiteral second) to: (self field: 1 ofNode: node on: b) align: 4;
		store: (self tree: aLiteral third on: b) to: (self field: 2 ofNode: node on: b) align: 4.
	^ node
]

{ #category : 'patterns' }
LLVMCoroutinePatterns class >> treeWalk [
	"A recursive coroutine. Use it to go through a tree, or anything that is nested, with a plain recursive function, while
	the one who takes the values sees just a sequence. Without coroutines one of both has to keep a stack by hand.

	Each node has a coroutine of its own. It yields the values of its left subtree, its own value, and those of its right
	subtree. For a subtree it calls itself and passes on what that coroutine yields. So a value climbs from its node to
	main, one level at a time, and a resume goes down again to the place where the walk stopped.

	The tree is     3
	              2   4
	            1
	and I print how 1, 2, 3 and 4 get to main: 'level 2: visit 1', 'level 1: pass 1', 'level 0: pass 1', 'main: got 1'.
	Level 0 is the root. A level closes when its subtree has no more values."

	<script: 'self treeWalk inspect'>
	| module |
	module := LLVMModule named: 'treeWalk'.
	self defineWalk: 'level' in: module.
	self mainIn: module do: [ :b |
		| root |
		root := self walk: 'level' tree: #( #( 1 2 nil ) 3 4 ) on: b.
		self valuesOf: root on: b do: [ :value | b printLine: 'main: got %d' with: { value } ].
		b coroDestroy: root ].
	^ module
]

{ #category : 'private' }
LLVMCoroutinePatterns class >> valuesOf: handle on: b do: aBlock [
	"Emit a loop over all i32 that a coroutine yields: until it is done, aBlock emits what to do with the value in its
	promise, and the coroutine is resumed."

	b
		while: [ self isNotDone: handle on: b ]
		do: [
			aBlock value: (b load: LLVMType i32 fromPromiseOf: handle align: 4).
			b coroResume: handle ]
]

{ #category : 'private' }
LLVMCoroutinePatterns class >> waiterIn: pairValue on: b [
	"The address of the handle in a pairType."

	^ b gepStruct: self pairType ptr: pairValue indices: #( 0 0 )
]

{ #category : 'private' }
LLVMCoroutinePatterns class >> walk: aName tree: aLiteral on: b [
	"Build the tree and call the coroutine of defineWalk:in: for its root, which is level 0."

	^ b call: aName returnType: LLVMType ptr args: {
			  (self tree: aLiteral on: b).
			  (LLVMValue i32: 0) }
]
