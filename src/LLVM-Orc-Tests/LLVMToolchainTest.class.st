"
I verify how `LLVMToolchain` finds the LLVM tools, lowers modules and runs programs, and what it says when that fails.
"
Class {
	#name : 'LLVMToolchainTest',
	#superclass : 'TestCase',
	#instVars : [
		'toolchain'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'helpers' }
LLVMToolchainTest >> newToolchain [

	^ LLVMToolchain new
]

{ #category : 'helpers' }
LLVMToolchainTest >> programDoing: aBlock [
	"A module whose function main has the code of the block, which gets the builder."

	^ (LLVMModule named: 'm')
		  defineFunction: 'main' returnType: LLVMType i32 paramTypes: {  } do: [ :b |
			  aBlock value: b.
			  b ret: (LLVMValue i32: 0) ];
		  yourself
]

{ #category : 'helpers' }
LLVMToolchainTest >> programRepeating: anInteger do: aBlock [
	"The code of the block in a loop. The counter is volatile, so the loop stays."

	^ self programDoing: [ :b |
		  | counter value |
		  counter := b alloca: LLVMType i64 name: 'counter' align: 8.
		  b store: (LLVMValue i64: 0) to: counter align: 8.
		  b
			  while: [
				  value := b loadVolatile: LLVMType i64 from: counter align: 8.
				  b icmp: #ult lhs: value rhs: (LLVMValue i64: anInteger) ]
			  do: [
				  aBlock value: b.
				  b store: (b add: value and: (LLVMValue i64: 1)) to: counter align: 8 ] ]
]

{ #category : 'running' }
LLVMToolchainTest >> setUp [

	super setUp.
	toolchain := self newToolchain
]

{ #category : 'helpers' }
LLVMToolchainTest >> shouldRun: aModule failWith: aString [

	self skipWithout: toolchain missingToolsToRun.
	self
		should: [ toolchain outputOf: aModule passes: 'default<O2>' ]
		raise: Error
		whoseDescriptionIncludes: 'The program ' , aString
		description: 'no error with "' , aString , '"'
]

{ #category : 'helpers' }
LLVMToolchainTest >> skipWithout: aTextOrNil [
	"A tool that is missing, named by the toolchain."

	aTextOrNil ifNotNil: [ self skip: aTextOrNil ]
]

{ #category : 'running' }
LLVMToolchainTest >> tearDown [

	toolchain ifNotNil: [ toolchain release ].
	super tearDown
]

{ #category : 'tests - documentation' }
LLVMToolchainTest >> testExampleOfTheClassComment [
	"It makes a program for this machine, in my subclass too."

	| native missing parts |
	native := LLVMToolchain new.
	missing := [ native missingToolsToRun ] ensure: [ native release ].
	self skipWithout: missing.
	parts := LLVMToolchain comment splitOn: '```'.
	self assert: parts size equals: 3.
	self assert: (LLVMToolchain compiler evaluate: (parts second allButFirst: 'smalltalk' size)) equals: 'the answer is 42' , String lf
]

{ #category : 'tests - running' }
LLVMToolchainTest >> testExitCodeOfACommand [
	"The last one ends the shell itself."

	self assert: (#( 'true' 'exit 3' 'kill -9 $$' ) collect: [ :each | toolchain exitCodeOf: each ]) equals: #( 0 3 137 )
]

{ #category : 'tests - lowering' }
LLVMToolchainTest >> testFailingToolShowsItsErrorText [

	self skipWithout: toolchain missingTools.
	self
		should: [ toolchain lower: (LLVMModule named: 'm') passes: 'no-such-pass' ]
		raise: Error
		whoseDescriptionIncludes: 'unknown module pass ''no-such-pass'''
		description: 'no error'
]

{ #category : 'tests - running' }
LLVMToolchainTest >> testLongProgramIsStopped [
	"The program needs several seconds, and would end."

	toolchain secondsToRun: 1.
	self shouldRun: (self programRepeating: 4000000000 do: [ :b |  ]) failWith: 'was stopped after 1 s of processor time'
]

{ #category : 'tests - lowering' }
LLVMToolchainTest >> testLowersAModule [

	| module lowered |
	self skipWithout: toolchain missingTools.
	module := LLVMModule named: 'm'.
	module defineFunction: 'double' returnType: LLVMType i32 paramTypes: { LLVMType i32 } do: [ :b :function |
		b ret: (b add: (function argumentAt: 1) and: (function argumentAt: 1)) ].
	lowered := toolchain lower: module passes: 'instcombine'.
	self assert: (lowered includesSubstring: '= shl i32 %p1, 1')
]

{ #category : 'tests - finding' }
LLVMToolchainTest >> testMissingLinkerIsReportedForAProgram [

	self withTools: #( 'opt' ) do: [
		self assert: toolchain missingToolsToRun equals: 'opt/llc not available on PATH: no llc' ].
	self withTools: #( 'opt' 'llc' ) do: [
		self assert: toolchain missingTools isNil.
		self assert: toolchain missingToolsToRun equals: 'opt/llc not available on PATH: no cc' ].
	#( 'clang' 'cc' ) do: [ :each |
		self withTools: { 'opt'. 'llc'. each } do: [ self assert: toolchain missingToolsToRun isNil ] ]
]

{ #category : 'tests - finding' }
LLVMToolchainTest >> testMissingToolIsReported [

	#( #( ) 'opt' #( 'opt' ) 'llc' #( 'llc' ) 'opt' ) pairsDo: [ :present :missing |
		self withTools: present do: [
			self assert: toolchain missingTools equals: 'opt/llc not available on PATH: no ' , missing ] ].
	self withTools: #( 'opt' 'llc' ) do: [ self assert: toolchain missingTools isNil ]
]

{ #category : 'tests - running' }
LLVMToolchainTest >> testPrintsSeveralNumbersInALine [

	self skipWithout: toolchain missingToolsToRun.
	self
		assert: (toolchain
				 outputOf: (self programDoing: [ :b | b printLine: 'level %d: visit %d' with: { LLVMValue i32: 7. LLVMValue i32: -2 } ])
				 passes: 'default<O2>')
		equals: 'level 7: visit -2' , String lf
]

{ #category : 'tests - running' }
LLVMToolchainTest >> testProgramThatFails [

	self
		shouldRun: (self programDoing: [ :b |
				 b callIntrinsic: 'llvm.trap' returnType: LLVMType void paramTypes: {  } args: {  } name: '' ])
		failWith: 'failed with exit code 1'
]

{ #category : 'tests - running' }
LLVMToolchainTest >> testProgramThatPrintsTooMuchIsStopped [
	"The program would print 20 MB."

	self
		shouldRun: (self programRepeating: 1000000 do: [ :b | b printLine: 'this is a longer line' ])
		failWith: 'was stopped because it printed too much'
]

{ #category : 'tests - lowering' }
LLVMToolchainTest >> testReleaseDeletesTheFiles [

	self assert: toolchain directory exists.
	toolchain release.
	self deny: toolchain directory exists
]

{ #category : 'tests - finding' }
LLVMToolchainTest >> testRunWithoutTheTool [

	self withTools: #(  ) do: [
		self
			should: [ toolchain lower: (LLVMModule named: 'm') passes: 'instcombine' ]
			raise: Error
			whoseDescriptionIncludes: 'There is no opt'
			description: 'no error' ]
]

{ #category : 'tests - running' }
LLVMToolchainTest >> testRunsAProgram [

	| module |
	self skipWithout: toolchain missingToolsToRun.
	module := self programDoing: [ :b |
		          b
			          printLine: 'main: %d' with: { LLVMValue i32: 42 };
			          printLine: 'main: end' ].
	self assert: (toolchain outputOf: module passes: 'default<O2>') lines equals: #( 'main: 42' 'main: end' )
]

{ #category : 'tests - finding' }
LLVMToolchainTest >> testToolFromTheEnvironment [
	"The variable of the tool comes first, then the PATH."

	| directory tools find |
	directory := FileLocator temp / ('llvm_toolchain_test_' , UUID new asString36).
	tools := #( 'a' 'b' ) collect: [ :each | (directory / each) ensureCreateDirectory / 'strange-tool' ].
	find := [ :variable :path |
	        self
		        withEnvironment: { 'LLVMIR_STRANGE-TOOL' -> variable. 'PATH' -> path. 'HOME' -> directory fullName }
		        do: [ LLVMToolchain toolNamed: 'strange-tool' ] ].
	[
	tools do: [ :each | each ensureCreateFile ].
	self assert: (find value: nil value: '/nowhere::' , tools second parent fullName , ':' , tools first parent fullName) equals: tools second fullName.
	self assert: (find value: tools first fullName value: tools second parent fullName) equals: tools first fullName.
	self assert: (find value: nil value: '/nowhere') isNil ] ensure: [ directory ensureDeleteAll ]
]

{ #category : 'helpers' }
LLVMToolchainTest >> withEnvironment: associations do: aBlock [
	"The variables have these values, or are missing where the value is nil, while aBlock runs."

	| environment set old |
	environment := OSEnvironment current.
	set := [ :pairs |
	       pairs do: [ :each |
		       each value
			       ifNil: [ environment removeKey: each key ]
			       ifNotNil: [ environment at: each key put: each value ] ] ].
	old := associations collect: [ :each | each key -> (environment at: each key ifAbsent: [ nil ]) ].
	set value: associations.
	^ aBlock ensure: [ set value: old ]
]

{ #category : 'helpers' }
LLVMToolchainTest >> withTools: toolNames do: aBlock [
	"This machine has only these tools while aBlock runs."

	| given others |
	given := toolNames collect: [ :each | 'LLVMIR_' , each asUppercase -> '/bin/sh' ].
	others := #( 'opt' 'llc' 'clang' 'cc' 'wasm-ld' 'node' ) reject: [ :each | toolNames includes: each ].
	^ self
		  withEnvironment: given , (others collect: [ :each | 'LLVMIR_' , each asUppercase -> nil ])
			  , { 'PATH' -> '/nowhere'. 'HOME' -> '/nowhere' }
		  do: aBlock
]
