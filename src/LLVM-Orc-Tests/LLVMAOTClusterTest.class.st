"
I verify what `LLVMAOTClusterCompiler` merges into one native function when a send site has a recorded receiver class.
"
Class {
	#name : 'LLVMAOTClusterTest',
	#superclass : 'TestCase',
	#instVars : [
		'helperClass'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'running' }
LLVMAOTClusterTest >> setUp [

	super setUp.
	helperClass := (Object << #LLVMAOTClusterTestHelper package: 'LLVM-Orc-Tests-Temp') install
]

{ #category : 'running' }
LLVMAOTClusterTest >> tearDown [

	helperClass ifNotNil: [ helperClass removeFromSystem ].
	super tearDown
]

{ #category : 'helpers' }
LLVMAOTClusterTest >> irCalling: aSource [
	"The IR of a method that sends the one-argument message compiled from aSource to the helper, with the recorded receiver class of that send."

	| callee caller |
	callee := helperClass >> (helperClass compile: aSource).
	caller := helperClass >> (helperClass compile: 'call: x ^ self ' , callee selector , ' x').
	^ self irOf: caller calling: callee calleeSites: nil
]

{ #category : 'helpers' }
LLVMAOTClusterTest >> irOf: caller calling: callee calleeSites: picMapOrNil [

	^ (LLVMAOTSliceLowering new
		   targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		   enableClusterInlining: true;
		   speculativeEpoch: 9;
		   picFeedback: (self siteIn: caller to: callee);
		   picResolverBlock: [ :method | method == callee ifTrue: [ picMapOrNil ] ];
		   lowerMethod: caller) irString
]

{ #category : 'helpers' }
LLVMAOTClusterTest >> siteIn: caller to: callee [
	"The PIC map of caller with one entry: its first send with as many arguments as callee has, recorded with the helper class as receiver."

	| calleeBytes sendPc isQuick site |
	calleeBytes := LLVMAOTSpeculativeInliner extractBytecodesFrom: callee.
	isQuick := callee primitive between: 256 and: 519.
	sendPc := ((LLVMSistaDecoder decodeMethod: caller) instructions detect: [ :ins |
		           (ins opcode between: 96 and: 175) and: [ ins sendNumArgs = callee numArgs ] ]) pc.
	site := LLVMOrcPicSite fromPrimitiveTuple: {
			   sendPc.
			   callee numArgs.
			   (isQuick ifTrue: [ 2 ] ifFalse: [ 1 ]).
			   helperClass basicIdentityHash.
			   (LLVMAOTFrameModel headerOopForMethod: callee).
			   (LLVMAOTRuntimeABI
				    fnv1a64ForHeaderOop: (LLVMAOTFrameModel headerOopForMethod: callee)
				    bytecodes: calleeBytes).
			   calleeBytes size.
			   (isQuick ifTrue: [ callee primitive ] ifFalse: [ 0 ]).
			   (LLVMAOTRuntimeABI literalHashForMethod: callee) }.
	site resolvedCalleeMethod: callee.
	^ Dictionary new
		  at: sendPc put: site;
		  yourself
]

{ #category : 'tests' }
LLVMAOTClusterTest >> testASpecialSelectorSendUsesItsRecordedClassLikeALiteralSend [
	"#nextPut: has its own bytecode, #next: is a literal. Both sends merge a good callee, inline a tiny one, and otherwise leave no trace of the attempt."

	#( nextPut: next: ) do: [ :selector |
		| ir |
		ir := self irCalling: selector , ' x ^ x min: 3'.
		self assert: (ir includesSubstring: 'call i1 @orc_cluster_1(').
		self assert: (ir includesSubstring: 'cluster_fb:').
		ir := self irCalling: selector , ' x ^ x'.
		self assert: (ir includesSubstring: 'spec_fb:').
		ir := self irCalling: selector , ' x <primitive: 60> ^ x foo'.
		self deny: (ir includesSubstring: '_fb:') ]
]

{ #category : 'tests' }
LLVMAOTClusterTest >> testQuickMethodInAMergedCallee [
	"A quick method is merged alike when its site recorded the class and when the class follows from the receiver (self)."

	#( 'two ^ 2' '17' 'none ^ nil' '%ld.1' 'same' '%ld.6' ) pairsDo: [ :source :result |
		| quick callee caller unrecorded recorded |
		quick := helperClass >> (helperClass compile: source).
		callee := helperClass >> (helperClass compile: 'next: x ^ self ' , quick selector).
		caller := helperClass >> (helperClass compile: 'call: x ^ self next: x').
		unrecorded := self irOf: caller calling: callee calleeSites: nil.
		recorded := self
			            irOf: caller
			            calling: callee
			            calleeSites: (self siteIn: callee to: quick).
		self assert: unrecorded equals: recorded.
		self assert: (unrecorded includesSubstring: 'call i1 @orc_cluster_1(').
		self assert: (unrecorded includesSubstring: 'cqp_1_ok:' , String lf , '  store i64 ' , result , ',') ]
]

{ #category : 'tests' }
LLVMAOTClusterTest >> testMinIsMergedOnlyWhenIntegersAndFloatsShareIt [
	"The merged code of min: takes two integers or two floats, so both classes must understand min: with the method of Magnitude."

	| source |
	source := 'lowest: x ^ x min: 3'.
	self assert: ((self irCalling: source) includesSubstring: 'cmm_sf_').
	[
	SmallFloat64 compile: 'min: aMagnitude ^ super min: aMagnitude'.
	self deny: ((self irCalling: source) includesSubstring: 'cmm_sf_') ] ensure: [
		SmallFloat64 removeSelector: #min: ]
]
