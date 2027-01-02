"
Runs a piece of generated IR, without LLVM, so that a test can check what the code does and not how it is written.

I know the integer instructions of the lowerers and the stencils. Anything else is an error, and so is reading a name or
a byte of memory that nobody wrote. I stop at a tail call, at `unreachable` or at a branch to a block that is not in my
lines. Then
- `target` is the name of the function or of the block;
- `arguments` are those of the tail call;
- `block` is the block I left from.

A global that nobody wrote holds its own address. So a call through a hole or through a dispatch table names the hole, or the
table and the offset in it, as its target. Other calls only go to `calls`, and answer `callResult`.
"
Class {
	#name : 'LLVMIrMachine',
	#superclass : 'Object',
	#instVars : [
		'memory',
		'globals',
		'names',
		'block',
		'previousBlock',
		'target',
		'arguments',
		'calls',
		'callResult'
	],
	#category : 'LLVM-VMBackend-Tests',
	#package : 'LLVM-VMBackend-Tests'
}

{ #category : 'constants' }
LLVMIrMachine class >> argumentCountAddress [

	^ 16r4800
]

{ #category : 'instance creation' }
LLVMIrMachine class >> atBytecodeWithStack: anArray tosInRegister: aBoolean [
	"Answer a machine before a bytecode, with the values the handlers and the stencils are entered with."

	| machine top |
	machine := self new.
	top := self stackBottom - (anArray size * 8).
	anArray withIndexDo: [ :each :i | machine wordAt: top + (i - 1 * 8) put: each ].
	aBoolean ifTrue: [
		machine
			wordAt: top put: 999;
			valueOf: '%tos' put: anArray first ].
	0 to: 15 do: [ :i | machine integerAt: self ipAddress + i size: 1 put: 100 + i ].
	machine
		valueOf: '%sp' put: (aBoolean
				 ifTrue: [ top + 8 ]
				 ifFalse: [ top ]);
		valueOf: '%ip' put: self ipAddress;
		valueOf: '%fp' put: 16r5000;
		valueOf: '%fpb' put: 16r5000;
		valueOf: '%method' put: self ipAddress - 16;
		valueOf: '%vm' put: self vmAddress;
		immediate: 'cur_ip_off' put: 16;
		immediate: 'caller_ip_off' put: 18;
		immediate: 'target_ip_off' put: 22;
		vmFieldAt: LLVMHotStateOffsets offStackLimP put: self stackLimitAddress;
		valueOf: '%vm_limp' put: self stackLimitAddress;
		integerAt: (machine valueOf: '@ioHeartbeatPollCountdown') size: 4 put: 100;
		vmFieldAt: LLVMHotStateOffsets offArgcP put: self argumentCountAddress;
		valueOf: '%vm_true' put: self trueOop;
		valueOf: '%vm_false' put: self falseOop;
		vmFieldAt: LLVMHotStateOffsets offTrue put: self trueOop;
		vmFieldAt: LLVMHotStateOffsets offFalse put: self falseOop.
	aBoolean ifFalse: [ machine valueOf: '%tos' put: #poison ].
	^ machine
]

{ #category : 'constants' }
LLVMIrMachine class >> falseOop [

	^ 16r7010
]

{ #category : 'constants' }
LLVMIrMachine class >> ipAddress [

	^ 16r6010
]

{ #category : 'constants' }
LLVMIrMachine class >> stackBottom [
	"The address after the last slot."

	^ 16r3000
]

{ #category : 'constants' }
LLVMIrMachine class >> stackLimitAddress [

	^ 16r4900
]

{ #category : 'constants' }
LLVMIrMachine class >> trueOop [

	^ 16r7000
]

{ #category : 'constants' }
LLVMIrMachine class >> vmAddress [

	^ 16r4000
]

{ #category : 'accessing' }
LLVMIrMachine >> arguments [

	^ arguments
]

{ #category : 'private' }
LLVMIrMachine >> binary: operator with: a with: b bits: bits [

	operator = 'add' ifTrue: [ ^ a + b ].
	operator = 'sub' ifTrue: [ ^ a - b ].
	operator = 'and' ifTrue: [ ^ a bitAnd: b ].
	operator = 'or' ifTrue: [ ^ a bitOr: b ].
	operator = 'xor' ifTrue: [ ^ a bitXor: b ].
	operator = 'shl' ifTrue: [ ^ a bitShift: b ].
	operator = 'lshr' ifTrue: [ ^ a bitShift: b negated ].
	operator = 'ashr' ifTrue: [ ^ (self signed: a bits: bits) bitShift: b negated ].
	self error: 'unknown instruction: ' , operator
]

{ #category : 'private' }
LLVMIrMachine >> bitsOf: aType [

	^ aType = 'ptr'
		  ifTrue: [ 64 ]
		  ifFalse: [ aType allButFirst asInteger ]
]

{ #category : 'accessing' }
LLVMIrMachine >> block [

	^ block
]

{ #category : 'accessing' }
LLVMIrMachine >> callResult: anArray [
	"What the calls that are not tail calls answer, one value for each field."

	callResult := anArray
]

{ #category : 'accessing' }
LLVMIrMachine >> calls [
	"The arguments of each call that was not a tail call."

	^ calls
]

{ #category : 'private' }
LLVMIrMachine >> compare: predicate with: a with: b bits: bits [

	| x y operator |
	predicate = 'eq' ifTrue: [ ^ a = b ].
	predicate = 'ne' ifTrue: [ ^ a ~= b ].
	x := a.
	y := b.
	predicate first = $s ifTrue: [
		x := self signed: a bits: bits.
		y := self signed: b bits: bits ].
	operator := predicate allButFirst.
	operator = 'lt' ifTrue: [ ^ x < y ].
	operator = 'le' ifTrue: [ ^ x <= y ].
	operator = 'gt' ifTrue: [ ^ x > y ].
	operator = 'ge' ifTrue: [ ^ x >= y ].
	self error: 'unknown comparison: ' , predicate
]

{ #category : 'private' }
LLVMIrMachine >> globalAt: aName [

	^ globals at: aName ifAbsentPut: [ 16r700000000000 + (globals size * 4096) ]
]

{ #category : 'accessing' }
LLVMIrMachine >> immediate: aName put: anInteger [
	"The value the JIT patches into the hole: an address on x86-64, a word of the pool on AArch64."

	globals at: '@__vm_imm_' , aName put: anInteger.
	self integerAt: (self globalAt: '@__vm_hole_' , aName) size: 4 put: anInteger
]

{ #category : 'private' }
LLVMIrMachine >> indexOfLabel: aLabel in: lines [
	"0 when the block is somewhere else."

	previousBlock := block.
	block := aLabel.
	^ lines findFirst: [ :line | (LLVMCanonicalModule parseLabelLine: line) = aLabel ]
]

{ #category : 'initialization' }
LLVMIrMachine >> initialize [

	super initialize.
	memory := Dictionary new.
	globals := Dictionary new.
	names := Dictionary new.
	calls := OrderedCollection new
]

{ #category : 'memory' }
LLVMIrMachine >> integerAt: address size: size [

	(memory includesKey: address) ifFalse: [
		(self nameOfAddress: address) ifNotNil: [ ^ address ] ].
	^ (size - 1 to: 0 by: -1)
		  inject: 0
		  into: [ :sum :i |
			  (sum bitShift: 8) + (memory
				   at: address + i
				   ifAbsent: [ self error: 'nothing was written at ' , address printString ]) ]
]

{ #category : 'memory' }
LLVMIrMachine >> integerAt: address size: size put: anInteger [

	0 to: size - 1 do: [ :i |
		memory at: address + i put: ((anInteger bitShift: i * -8) bitAnd: 255) ]
]

{ #category : 'accessing' }
LLVMIrMachine >> nameOfAddress: address [
	"A global and the offset in it, or nil."

	^ globals associations
		  detect: [ :each |
			  each value >= 16r700000000000 and: [ address between: each value and: each value + 4095 ] ]
		  ifFound: [ :each |
			  address = each value
				  ifTrue: [ each key ]
				  ifFalse: [ each key , '+' , (address - each value) printString ] ]
		  ifNone: [ nil ]
]

{ #category : 'running' }
LLVMIrMachine >> run: lines [
	"Run a whole function, its first line included. The names of its parameters must have values."

	(lines first beginsWith: 'define ') ifFalse: [ self error: 'not a function: ' , lines first ].
	block := '0'.
	self runLines: lines index: 2
]

{ #category : 'running' }
LLVMIrMachine >> run: lines from: aLabel [

	self runLines: lines index: 1 + (self indexOfLabel: aLabel in: lines).
	^ self
]

{ #category : 'private' }
LLVMIrMachine >> runCall: line result: resultOrNil [
	"Answer whether the code goes on after the call."

	| start passed callee |
	start := (line includes: $")
		         ifTrue: [ 2 + (line findLastOccurrenceOfString: '"(' startingAt: 1) ]
		         ifFalse: [ 1 + (line indexOf: $() ].
	passed := ((line copyFrom: start to: (line lastIndexOf: $)) - 1) splitOn: ', ') collect: [ :each |
		          self valueOf: each substrings last bits: (self bitsOf: each substrings first) ].
	(line includesSubstring: 'asm ""') ifTrue: [
		names at: resultOrNil put: passed first.
		^ true ].
	(line includesSubstring: 'musttail ') ifFalse: [
		calls add: passed.
		resultOrNil ifNotNil: [ names at: resultOrNil put: callResult ].
		^ true ].
	callee := (line copyFrom: 1 to: start - 2) substrings last.
	target := callee first = $@
		          ifTrue: [ callee ]
		          ifFalse: [ self nameOfAddress: (self valueOf: callee bits: 64) ].
	arguments := passed.
	^ false
]

{ #category : 'private' }
LLVMIrMachine >> runInstruction: tokens result: resultOrNil [

	| operator type bits |
	operator := tokens first.
	type := tokens second.
	operator = 'load' ifTrue: [
		^ names
			  at: resultOrNil
			  put: (self integerAt: (self valueOf: tokens fourth bits: 64) size: (self bitsOf: type) + 7 // 8) ].
	operator = 'store' ifTrue: [
		^ self
			  integerAt: (self valueOf: tokens fifth bits: 64)
			  size: (self bitsOf: type) + 7 // 8
			  put: (self valueOf: tokens third bits: (self bitsOf: type)) ].
	operator = 'getelementptr' ifTrue: [
		| element |
		element := (type first = $[
			            ifTrue: [ tokens fourth ]
			            ifFalse: [ type ]) copyWithout: $].
		^ names
			  at: resultOrNil
			  put: (self valueOf: (tokens at: 1 + (tokens lastIndexOf: 'ptr')) bits: 64)
				  + ((self signed: (self valueOf: tokens last bits: 64) bits: 64) * ((self bitsOf: element) // 8)) ].
	operator = 'extractvalue' ifTrue: [
		^ names
			  at: resultOrNil
			  put: ((names at: (tokens at: tokens size - 1)) at: tokens last asInteger + 1) ].
	operator = 'phi' ifTrue: [
		| pair |
		pair := 4 to: tokens size by: 4.
		pair := pair detect: [ :i | (tokens at: i + 1) = ('%' , previousBlock) ].
		^ names at: resultOrNil put: (self valueOf: (tokens at: pair) bits: (self bitsOf: type)) ].
	operator = 'select' ifTrue: [
		^ names
			  at: resultOrNil
			  put: ((self valueOf: tokens third bits: 1) = 1
					   ifTrue: [ self valueOf: tokens fifth bits: (self bitsOf: tokens fourth) ]
					   ifFalse: [ self valueOf: (tokens at: 7) bits: (self bitsOf: (tokens at: 6)) ]) ].
	operator = 'icmp' ifTrue: [
		bits := self bitsOf: tokens third.
		^ names at: resultOrNil put: ((self
				   compare: type
				   with: (self valueOf: tokens fourth bits: bits)
				   with: (self valueOf: tokens fifth bits: bits)
				   bits: bits)
				   ifTrue: [ 1 ]
				   ifFalse: [ 0 ]) ].
	bits := self bitsOf: type.
	(tokens size = 5 and: [ tokens fourth = 'to' ]) ifTrue: [
		| value to |
		to := self bitsOf: tokens fifth.
		value := self valueOf: tokens third bits: bits.
		operator = 'sext' ifTrue: [ value := self signed: value bits: bits ].
		(#( 'sext' 'zext' 'trunc' 'inttoptr' 'ptrtoint' ) includes: operator) ifFalse: [
			self error: 'unknown instruction: ' , operator ].
		^ names at: resultOrNil put: (value bitAnd: (1 bitShift: to) - 1) ].
	names
		at: resultOrNil
		put: ((self
				  binary: operator
				  with: (self valueOf: tokens third bits: bits)
				  with: (self valueOf: tokens fourth bits: bits)
				  bits: bits) bitAnd: (1 bitShift: bits) - 1)
]

{ #category : 'private' }
LLVMIrMachine >> runLines: lines index: start [

	| index |
	index := start.
	[
		| line tokens result |
		line := lines at: index.
		index := index + 1.
		tokens := self tokensOf: line.
		(tokens size > 2 and: [ tokens second = '=' ]) ifTrue: [
			result := tokens first.
			tokens := tokens allButFirst: 2 ].
		(tokens size = 1 and: [ tokens first = 'unreachable' ]) ifTrue: [
			target := 'unreachable'.
			^ self ].
		(tokens includes: 'call')
			ifTrue: [ (self runCall: line result: result) ifFalse: [ ^ self ] ]
			ifFalse: [
				(tokens isNotEmpty and: [ tokens first = 'br' ])
					ifTrue: [
						| label from |
						label := tokens size = 3
							         ifTrue: [ tokens third ]
							         ifFalse: [
								         (self valueOf: tokens third bits: 1) = 1
									         ifTrue: [ tokens fifth ]
									         ifFalse: [ tokens at: 7 ] ].
						from := block.
						index := 1 + (self indexOfLabel: label allButFirst in: lines).
						index = 1 ifTrue: [
							target := block.
							block := from.
							^ self ] ]
					ifFalse: [
						(LLVMCanonicalModule parseLabelLine: line)
							ifNotNil: [ :label | block := label ]
							ifNil: [
								tokens isEmpty ifFalse: [ self runInstruction: tokens result: result ] ] ] ] ] repeat
]

{ #category : 'private' }
LLVMIrMachine >> signed: anInteger bits: bits [

	^ (anInteger bitAt: bits) = 1
		  ifTrue: [ anInteger - (1 bitShift: bits) ]
		  ifFalse: [ anInteger ]
]

{ #category : 'memory' }
LLVMIrMachine >> stackFrom: sp [
	"The words from sp to the bottom, top first."

	^ (sp to: self class stackBottom - 8 by: 8) collect: [ :address | self wordAt: address ]
]

{ #category : 'accessing' }
LLVMIrMachine >> target [

	^ target
]

{ #category : 'private' }
LLVMIrMachine >> tokensOf: line [
	"The words of the line, without commas, metadata and the flags that change no result."

	| code |
	code := line copyReplaceAll: ', !' with: ' !'.
	code := (code copyUpTo: $!) copyReplaceAll: ',' with: ' '.
	^ code substrings reject: [ :each |
		  #( 'inbounds' 'nuw' 'nsw' 'samesign' 'disjoint' 'volatile' ) includes: each ]
]

{ #category : 'accessing' }
LLVMIrMachine >> valueOf: aToken [

	^ self valueOf: aToken bits: 64
]

{ #category : 'private' }
LLVMIrMachine >> valueOf: aToken bits: bits [

	aToken first = $% ifTrue: [
		^ names at: aToken ifAbsent: [ self error: 'no value for ' , aToken ] ].
	aToken first = $@ ifTrue: [ ^ self globalAt: aToken ].
	aToken = 'poison' ifTrue: [ ^ #poison ].
	(#( 'null' 'false' ) includes: aToken) ifTrue: [ ^ 0 ].
	aToken = 'true' ifTrue: [ ^ 1 ].
	^ aToken asInteger bitAnd: (1 bitShift: bits) - 1
]

{ #category : 'accessing' }
LLVMIrMachine >> valueOf: aName put: anInteger [

	names at: aName put: anInteger
]

{ #category : 'memory' }
LLVMIrMachine >> vmFieldAt: offset [

	^ self wordAt: self class vmAddress + offset
]

{ #category : 'memory' }
LLVMIrMachine >> vmFieldAt: offset put: anInteger [

	self wordAt: self class vmAddress + offset put: anInteger
]

{ #category : 'memory' }
LLVMIrMachine >> wordAt: address [

	^ self integerAt: address size: 8
]

{ #category : 'memory' }
LLVMIrMachine >> wordAt: address put: anInteger [

	self integerAt: address size: 8 put: anInteger
]
