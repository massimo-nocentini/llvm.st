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

	| callee caller calleeBytes site sendPc |
	callee := helperClass >> (helperClass compile: aSource).
	caller := helperClass >> (helperClass compile: 'call: x ^ self ' , callee selector , ' x').
	calleeBytes := LLVMAOTSpeculativeInliner extractBytecodesFrom: callee.
	sendPc := ((LLVMSistaDecoder decodeMethod: caller) instructions detect: [ :ins |
		           (ins opcode between: 96 and: 175) and: [ ins sendNumArgs = 1 ] ]) pc.
	site := LLVMOrcPicSite fromPrimitiveTuple: {
			        sendPc.
			        1.
			        1.
			        helperClass basicIdentityHash.
			        (LLVMAOTFrameModel headerOopForMethod: callee).
			        (LLVMAOTRuntimeABI
				         fnv1a64ForHeaderOop: (LLVMAOTFrameModel headerOopForMethod: callee)
				         bytecodes: calleeBytes).
			        calleeBytes size.
			        0.
			        (LLVMAOTRuntimeABI literalHashForMethod: callee) }.
	site resolvedCalleeMethod: callee.
	^ (LLVMAOTSliceLowering new
		   targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		   enableClusterInlining: true;
		   speculativeEpoch: 9;
		   picFeedback: { sendPc -> site } asDictionary;
		   lowerMethod: caller) irString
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
