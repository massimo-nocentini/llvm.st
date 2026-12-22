"
I check sends and super sends with many arguments (up to 15), the forms that SistaV1
encodes with the extB prefix (225), alone or together with extA (224) in either order.

The classes are anonymous and their methods are compiled by the tests, one selector per
arity. Every scenario runs often enough for the JIT compilers (Cogit or Pass 2) to compile
both the caller and the callee, and it must give the same answers on every VM.
"
Class {
	#name : 'LLVMManyArgumentSendsTest',
	#superclass : 'TestCase',
	#instVars : [
		'base',
		'sub'
	],
	#category : 'LLVM-VMBackend-Tests',
	#package : 'LLVM-VMBackend-Tests'
}

{ #category : 'running' }
LLVMManyArgumentSendsTest >> setUp [

	super setUp.
	base := Object newAnonymousSubclass.
	sub := base newAnonymousSubclass.
	self arities do: [ :n |
		self compile: (self pattern: n) , ' ^ ' , (self weightedSum: n) in: base ]
]

{ #category : 'helpers' }
LLVMManyArgumentSendsTest >> arities [

	^ #( 3 7 8 9 14 15 )
]

{ #category : 'helpers' }
LLVMManyArgumentSendsTest >> argumentNames: n [

	^ (1 to: n) collect: [ :i | 'a' , i printString ]
]

{ #category : 'helpers' }
LLVMManyArgumentSendsTest >> compile: source in: aClass [

	| method |
	method := aClass compiler compile: source.
	aClass addSelectorSilently: method selector withMethod: method.
	^ method
]

{ #category : 'helpers' }
LLVMManyArgumentSendsTest >> expected: n from: k [
	"The weighted sum of k, k + 1 ... for n arguments"

	^ (1 to: n) inject: 0 into: [ :sum :i | sum + (i * (k + i - 1)) ]
]

{ #category : 'helpers' }
LLVMManyArgumentSendsTest >> highLiterals [
	"Statements that use up the first 32 literals, to force an extA prefix on the next send"

	^ String streamContents: [ :s |
		  s nextPutAll: ' x := nil. '.
		  1 to: 40 do: [ :i | s nextPutAll: 'x := ''lit' , i printString , '''. ' ] ]
]

{ #category : 'helpers' }
LLVMManyArgumentSendsTest >> iterations [
	"Well above the tier-up threshold of Pass 2 (16) and of Cogit"

	^ 120
]

{ #category : 'helpers' }
LLVMManyArgumentSendsTest >> pattern: n [
	"The message pattern: a1: a1 a2: a2 ... It also serves as a send that passes the arguments on"

	^ ' ' join: ((self argumentNames: n) collect: [ :a | a , ': ' , a ])
]

{ #category : 'helpers' }
LLVMManyArgumentSendsTest >> selector: n [

	^ (String streamContents: [ :s |
		   (self argumentNames: n) do: [ :a | s nextPutAll: a; nextPut: $: ] ]) asSymbol
]

{ #category : 'helpers' }
LLVMManyArgumentSendsTest >> send: n offset: offsetSource [
	"A send with the arguments k, k + 1 ..., the first of them being offsetSource"

	^ ' ' join: ((1 to: n) collect: [ :i |
			   'a' , i printString , ': ' , offsetSource , ' + ' , (i - 1) printString ])
]

{ #category : 'helpers' }
LLVMManyArgumentSendsTest >> swapPrefixesOf: aMethod before: sendByte [
	"Exchange the extA and extB prefixes in front of the first sendByte that has both.
	 The two orders mean the same; the image compiler only produces one of them."

	| copy pc |
	copy := aMethod copy.
	pc := (copy initialPC to: copy endPC - 5) detect: [ :i |
		      (copy at: i + 4) = sendByte and: [
			      ({ (copy at: i). (copy at: i + 2) } asSet = #( 224 225 ) asSet) ] ].
	#( 0 1 ) do: [ :k |
		| byte |
		byte := copy at: pc + k.
		copy at: pc + k put: (copy at: pc + 2 + k).
		copy at: pc + 2 + k put: byte ].
	^ copy
]

{ #category : 'helpers' }
LLVMManyArgumentSendsTest >> weightedSum: n [

	^ ' + ' join: ((1 to: n) collect: [ :i |
			   '(a' , i printString , ' * ' , i printString , ')' ])
]

{ #category : 'tests - contexts' }
LLVMManyArgumentSendsTest >> testArgumentsThroughThisContext [
	"The frame of the callee is married: read, change and return through its context"

	self arities do: [ :n |
		| caller object |
		self
			compile: (self pattern: n) , ' | c | c := thisContext.
				(c tempAt: ' , n printString , ') = a' , n printString , ' ifFalse: [ ^ #wrongLast ].
				c tempAt: ' , n printString , ' put: a1.
				a' , n printString , ' = a1 ifFalse: [ ^ #wrongStore ].
				(c sender method selector == #run:) ifFalse: [ ^ #wrongSender ].
				^ { a1. a2. a' , n printString , '. c numArgs. c receiver == self }'
			in: sub.
		caller := self compile: 'run: k ^ { 7. self ' , (self send: n offset: 'k') , ' . 9 }' in: sub.
		object := sub new.
		1 to: self iterations do: [ :k |
			self
				assert: (caller valueWithReceiver: object arguments: { k })
				equals: { 7. { k. (k + 1). k. n. true }. 9 } ] ]
]

{ #category : 'tests - contexts' }
LLVMManyArgumentSendsTest >> testBecomeWhileTheFrameIsActive [
	"The receiver and the last argument are exchanged with other objects inside the callee"

	self arities do: [ :n |
		| last |
		last := 'a' , n printString.
		self
			compile: (self pattern: n) , ' a1 value: self value: ' , last , '. ^ { self class. ' , last , '. a2 }'
			in: base.
		self compile: (self pattern: n) , ' ^ #notThisOne' in: sub.
		self compile: 'run: aBlock last: z ^ #notThisOne' in: sub.
		self
			compile: 'run: aBlock last: z | r | r := self a1: aBlock '
				, (' ' join: ((2 to: n) collect: [ :i |
						   'a' , i printString , ': ' , (i = n ifTrue: [ 'z' ] ifFalse: [ i printString ]) ]))
				, '. ^ { r. self class. z }'
			in: base.
		1 to: self iterations do: [ :k |
			| object other result swap |
			object := base new.
			other := sub new.
			swap := k \\ 10 = 0.
			result := object
				          run: [ :rcvr :z |
					          swap ifTrue: [ { rcvr. z } elementsForwardIdentityTo: { other. 'swapped' copy } ] ]
				          last: 'last' , k printString.
			swap
				ifTrue: [
					self assert: result first first identicalTo: sub.
					self assert: result first second equals: 'swapped'.
					self assert: result second identicalTo: sub.
					self assert: result third equals: 'swapped' ]
				ifFalse: [
					self assert: result first first identicalTo: base.
					self assert: result third equals: 'last' , k printString ].
			self assert: result first third equals: 2 ] ]
]

{ #category : 'tests - contexts' }
LLVMManyArgumentSendsTest >> testDeepRecursionAndLargeFrames [
	"Frames with many arguments, temporaries and a deep operand stack, over several stack pages"

	self arities do: [ :n |
		| temps |
		temps := (1 to: 20) collect: [ :i | 't' , i printString ].
		self
			compile: (self pattern: n) , ' | ' , (' ' join: temps) , ' |
				a1 = 0 ifTrue: [ ^ a' , n printString , ' ].
				t20 := a1. t15 := a2.
				t1 := self ' , (' ' join: ((1 to: n) collect: [ :i |
						   'a' , i printString , ': '
						   , (i = 1 ifTrue: [ 'a1 - 1' ] ifFalse: [ 'a' , i printString ]) ])) , '.
				(t20 = a1 and: [ t15 = a2 and: [ t19 isNil ] ]) ifFalse: [ ^ #damaged ].
				^ (a1 + (a1 + (a1 + (a1 + (a1 + (a1 + (a1 + (a1 + t1)))))))) - (a1 * 8) + 1'
			in: sub.
		self
			assert: (sub new perform: (self selector: n) withArguments: { 3000 } , (2 to: n) asArray)
			equals: n + 3000.
		Smalltalk garbageCollect.
		self
			assert: (sub new perform: (self selector: n) withArguments: { 500 } , (2 to: n) asArray)
			equals: n + 500 ]
]

{ #category : 'tests - contexts' }
LLVMManyArgumentSendsTest >> testRecompilationWhileTheFrameIsActive [
	"The callee and the caller are replaced while both have an active frame"

	self arities do: [ :n |
		| object |
		object := sub new.
		self compile: (self pattern: n) , ' | r | r := a1 value. ^ r + a2 + a' , n printString in: sub.
		self
			compile: 'run: aBlock with: k ^ 1 + (self a1: aBlock '
				, (' ' join: ((2 to: n) collect: [ :i | 'a' , i printString , ': k + ' , i printString ])) , ')'
			in: sub.
		1 to: self iterations do: [ :k |
			self
				assert: (object run: [ 1000 ] with: k)
				equals: 1001 + k + 2 + k + n ].
		self
			assert: (object
					 run: [
						 self compile: (self pattern: n) , ' ^ 5' in: sub.
						 self compile: 'run: aBlock with: k ^ 70 + (self '
							 , (self send: n offset: 'k') , ')' in: sub.
						 2000 ]
					 with: 1)
			equals: 2001 + 1 + 2 + 1 + n.
		1 to: self iterations do: [ :k | self assert: (object run: nil with: k) equals: 75 ] ]
]

{ #category : 'tests - contexts' }
LLVMManyArgumentSendsTest >> testSteppingThenResuming [
	"Step a process into and through such a send, as a debugger does, then let it run"

	| finished |
	self arities do: [ :n |
		| object |
		object := sub new.
		self compile: (self pattern: n) , ' | t | t := a1 + a' , n printString , '. ^ self twice: t' in: sub.
		self compile: 'twice: t ^ t * 2' in: sub.
		self
			compile: 'run: k ^ { k. (self ' , (self send: n offset: 'k') , '). (self '
				, (self send: n offset: 'k') , ') }'
			in: sub.
		1 to: self iterations do: [ :k | object run: k ].
		1 to: 140 by: 3 do: [ :steps |
			| process result |
			result := nil.
			process := [ result := object run: steps ] newProcess.
			process priority: Processor activePriority + 1.
			steps timesRepeat: [
				(process isTerminated or: [ result notNil ]) ifFalse: [ process step ] ].
			finished := Time millisecondClockValue + 5000.
			process resume.
			[ result isNil and: [ Time millisecondClockValue < finished ] ] whileTrue: [ Processor yield ].
			self
				assert: result
				equals: { steps. (steps * 2 + n - 1 * 2). (steps * 2 + n - 1 * 2) } ] ]
]

{ #category : 'tests - control flow' }
LLVMManyArgumentSendsTest >> testExceptionsThroughTheFrame [

	self arities do: [ :n |
		| object unwound |
		object := sub new.
		unwound := 0.
		self compile: (self pattern: n) , ' | r | r := [ a1 value + a2 ] ensure: [ a3 value ]. ^ r + a' , n printString in: sub.
		self
			compile: 'run: aBlock ensure: last with: k ^ 1 + (self a1: aBlock a2: k a3: last '
				, (' ' join: ((4 to: n) collect: [ :i | 'a' , i printString , ': k + ' , i printString ])) , ')'
			in: sub.
		n = 3 ifFalse: [
			1 to: self iterations do: [ :k |
				| tries last |
				last := [ unwound := unwound + 1 ].
				tries := 0.
				self
					assert: ([ object run: [ Error signal ] ensure: last with: k ] on: Error do: [ :e | e return: -7 ])
					equals: -7.
				self
					assert: ([ object run: [ Warning signal ] ensure: last with: k ] on: Warning do: [ :w | w resume: 100 ])
					equals: 101 + k + k + n.
				self
					assert: ([ object run: [ (tries := tries + 1) < 3 ifTrue: [ Error signal ]. tries ] ensure: last with: k ]
							 on: Error
							 do: [ :e | e retry ])
					equals: 4 + k + k + n ].
			self assert: unwound equals: self iterations * 5 ] ]
]

{ #category : 'tests - control flow' }
LLVMManyArgumentSendsTest >> testNonLocalReturn [
	"The callee, and a block below it, evaluate a block that returns from the caller"

	self arities do: [ :n |
		| object |
		object := sub new.
		self compile: (self pattern: n) , ' #(1) do: [ :e | a1 value: a2 + e ]. ^ a' , n printString in: sub.
		self
			compile: 'run: k | r | r := self a1: [ :v | k odd ifTrue: [ ^ { #nonLocal. v } ]. v ] '
				, (' ' join: ((2 to: n) collect: [ :i | 'a' , i printString , ': k + ' , i printString ]))
				, '. ^ { #local. r }'
			in: sub.
		1 to: self iterations do: [ :k |
			self
				assert: (object run: k)
				equals: (k odd ifTrue: [ { #nonLocal. (k + 3) } ] ifFalse: [ { #local. (k + n) } ]) ] ]
]

{ #category : 'tests - control flow' }
LLVMManyArgumentSendsTest >> testProcessSwitchInsideTheFrame [
	"Several processes interleave inside the callee, and a timer interrupts them"

	self arities do: [ :n |
		| results done ticker stop |
		self
			compile: (self pattern: n) , ' | t | t := a1. Processor yield. t := t + a2. Processor yield. ^ t + a' , n printString
			in: sub.
		self
			compile: 'run: k | s | s := 0. 1 to: 60 do: [ :i | s := s + (self '
				, (self send: n offset: 'k + i') , ') ]. ^ s'
			in: sub.
		results := Array new: 4.
		done := Semaphore new.
		stop := false.
		ticker := [ [ stop ] whileFalse: [ (Delay forMilliseconds: 1) wait ] ] forkAt: Processor activePriority + 1.
		1 to: 4 do: [ :p |
			[ results at: p put: (sub new run: p * 100). done signal ] forkAt: Processor activePriority ].
		4 timesRepeat: [ self assert: (done waitTimeoutSeconds: 20) not ].
		stop := true.
		ticker terminate.
		self
			assert: results
			equals: ((1 to: 4) collect: [ :p |
					 (1 to: 60) inject: 0 into: [ :s :i | s + (3 * (p * 100 + i)) + 1 + n - 1 ] ]) asArray ]
]

{ #category : 'tests - sends' }
LLVMManyArgumentSendsTest >> testDoesNotUnderstand [

	self arities do: [ :n |
		| other |
		other := Object newAnonymousSubclass.
		self
			compile: 'doesNotUnderstand: m ^ { m selector. m arguments size. m arguments first. m arguments last }'
			in: other.
		self compile: 'run: k on: x ^ x ' , (self send: n offset: 'k') in: sub.
		1 to: self iterations do: [ :k |
			self
				assert: (sub new run: k on: other new)
				equals: { (self selector: n). n. k. (k + n - 1) }.
			self assert: (sub new run: k on: base new) equals: (self expected: n from: k) ].
		self should: [ sub new run: 1 on: nil ] raise: MessageNotUnderstood ]
]

{ #category : 'tests - sends' }
LLVMManyArgumentSendsTest >> testFailingPrimitiveWithManyArguments [

	self arities do: [ :n |
		self
			compile: (self pattern: n) , ' <primitive: ''noSuchPrimitive'' module: ''NoSuchModule''> ^ ' , (self weightedSum: n)
			in: sub.
		self compile: 'run: k ^ { 1. self ' , (self send: n offset: 'k') , ' }' in: sub.
		1 to: self iterations do: [ :k |
			self assert: (sub new run: k) equals: { 1. (self expected: n from: k) } ] ]
]

{ #category : 'tests - sends' }
LLVMManyArgumentSendsTest >> testLiteralIndexAbove31 [
	"extA and extB together, in both orders, for a send and for a super send"

	(self arities reject: [ :n | n < 8 ]) do: [ :n |
		| send superSend |
		send := self
			        compile: 'run: k | x | ' , self highLiterals , ' ^ { x. self ' , (self send: n offset: 'k') , ' }'
			        in: sub.
		superSend := self
			             compile: (self pattern: n) , ' | x | ' , self highLiterals , ' ^ 3 + (super ' , (self pattern: n) , ')'
			             in: sub.
		{
			{ send. superSend }.
			{ (self swapPrefixesOf: send before: 234). (self swapPrefixesOf: superSend before: 235) } } do: [ :pair |
			sub addSelectorSilently: #run: withMethod: pair first.
			sub addSelectorSilently: (self selector: n) withMethod: pair second.
			1 to: self iterations do: [ :k |
				self
					assert: (sub new run: k)
					equals: { 'lit40'. (3 + (self expected: n from: k)) } ] ] ]
]

{ #category : 'tests - sends' }
LLVMManyArgumentSendsTest >> testPerform [

	self arities do: [ :n |
		| args |
		args := (5 to: 4 + n) asArray.
		1 to: self iterations do: [ :k |
			args at: 1 put: k.
			self
				assert: (base new perform: (self selector: n) withArguments: args)
				equals: (self expected: n from: 5) - 5 + k ] ]
]

{ #category : 'tests - sends' }
LLVMManyArgumentSendsTest >> testPlainSends [

	self arities do: [ :n |
		self compile: 'run: k ^ (self ' , (self send: n offset: 'k') , ') + 1' in: sub.
		1 to: self iterations do: [ :k |
			self assert: (sub new run: k) equals: (self expected: n from: k) + 1 ] ]
]

{ #category : 'tests - sends' }
LLVMManyArgumentSendsTest >> testPolymorphicAndMegamorphicSites [
	"One call site, with 1, 2, 4, 5 and 12 receiver classes"

	self arities do: [ :n |
		| receivers |
		self compile: 'run: k on: x ^ x ' , (self send: n offset: 'k') in: sub.
		receivers := (1 to: 12) collect: [ :i |
			             | class |
			             class := base newAnonymousSubclass.
			             self compile: (self pattern: n) , ' ^ ' , (self weightedSum: n) , ' + ' , (i * 1000) printString in: class.
			             class new ].
		#( 1 2 4 5 12 ) do: [ :width |
			1 to: self iterations do: [ :k |
				| i |
				i := k \\ width + 1.
				self
					assert: (sub new run: k on: (receivers at: i))
					equals: (self expected: n from: k) + (i * 1000) ] ] ]
]

{ #category : 'tests - super sends' }
LLVMManyArgumentSendsTest >> testDirectedSuperSendInBlock [
	"super inside a block is a directed super send: extB >= 64, with the class on the stack"

	self arities do: [ :n |
		self
			compile: (self pattern: n) , ' | s | s := 0. #(1 2) do: [ :e | s := s + e + (super ' , (self pattern: n) , ') ]. ^ s'
			in: sub.
		1 to: self iterations do: [ :k |
			self
				assert: (sub new perform: (self selector: n) withArguments: (k to: k + n - 1) asArray)
				equals: 3 + (2 * (self expected: n from: k)) ].
		self
			compile: (self pattern: n) , ' | x | ' , self highLiterals , '^ [ :e | ' , self highLiterals , ' x size + e + (super ' , (self pattern: n) , ') ] value: 4'
			in: sub.
		1 to: self iterations do: [ :k |
			self
				assert: (sub new perform: (self selector: n) withArguments: (k to: k + n - 1) asArray)
				equals: 9 + (self expected: n from: k) ] ]
]

{ #category : 'tests - super sends' }
LLVMManyArgumentSendsTest >> testSuperSendToAClassWithoutHash [
	"The method is compiled before its first super send, while the superclass, which never had an
	 instance, has no class index yet: the send restarts in the interpreter at its first prefix"

	#( 2 7 9 15 ) do: [ :n |
		#( '' high ) do: [ :kind |
			| parent child object prefix |
			parent := Object newAnonymousSubclass.
			child := parent newAnonymousSubclass.
			prefix := kind = 'high' ifTrue: [ self highLiterals ] ifFalse: [ 'x := 0. ' ].
			self compile: (self pattern: n) , ' ^ ' , (self weightedSum: n) in: parent.
			self
				compile: (self pattern: n) , ' | x | ' , prefix , ' a1 < 0 ifTrue: [ ^ a2 ]. ^ 2 + (super ' , (self pattern: n) , ')'
				in: child.
			self compile: 'run: k ^ self ' , (self send: n offset: 'k') in: child.
			object := child new.
			-200 to: -1 do: [ :k | self assert: (object run: k) equals: k + 1 ].
			1 to: self iterations do: [ :k |
				self assert: (object run: k) equals: (self expected: n from: k) + 2 ] ] ]
]

{ #category : 'tests - super sends' }
LLVMManyArgumentSendsTest >> testSuperSends [
	"Also after the superclass method changes, and with a superclass method that is missing"

	self arities do: [ :n |
		self compile: (self pattern: n) , ' ^ 10 + (super ' , (self pattern: n) , ')' in: sub.
		self compile: 'run: k ^ self ' , (self send: n offset: 'k') in: sub.
		1 to: self iterations do: [ :k |
			self assert: (sub new run: k) equals: (self expected: n from: k) + 10 ].
		self compile: (self pattern: n) , ' ^ a' , n printString in: base.
		1 to: self iterations do: [ :k | self assert: (sub new run: k) equals: k + n + 9 ].
		base removeSelector: (self selector: n).
		self compile: 'doesNotUnderstand: m ^ m arguments last' in: base.
		1 to: self iterations do: [ :k | self assert: (sub new run: k) equals: k + n + 9 ] ]
]
