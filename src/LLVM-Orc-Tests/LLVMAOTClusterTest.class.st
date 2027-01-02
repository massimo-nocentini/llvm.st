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
	helperClass := (Object << #LLVMAOTClusterTestHelper
		                slots: #( #first #second );
		                package: 'LLVM-Orc-Tests-Temp') install
]

{ #category : 'running' }
LLVMAOTClusterTest >> tearDown [

	helperClass ifNotNil: [
		helperClass subclasses do: [ :each | each removeFromSystem ].
		helperClass removeFromSystem ].
	super tearDown
]

{ #category : 'helpers' }
LLVMAOTClusterTest >> artifactCalling: aSource [
	"The code of a method that sends the one-argument message compiled from aSource to the helper, with the recorded receiver class of that send."

	| callee caller |
	callee := helperClass >> (helperClass compile: aSource).
	caller := helperClass >> (helperClass compile: 'call: x ^ self ' , callee selector , ' x').
	^ self artifactOf: caller sites: (self siteIn: caller to: callee) calling: callee calleeSites: nil
]

{ #category : 'helpers' }
LLVMAOTClusterTest >> irCalling: aSource [

	^ (self artifactCalling: aSource) irString
]

{ #category : 'helpers' }
LLVMAOTClusterTest >> methodsMergedInto: anArtifact [
	"A change of one of these methods retires the code."

	^ anArtifact inlinedCalleeSnapshots collect: [ :each |
		  LLVMAOTSliceLowering methodFromInlinedCalleeSnapshot: each ]
]

{ #category : 'helpers' }
LLVMAOTClusterTest >> artifactOf: caller sites: callerPicMap calling: callee calleeSites: picMapOrNil [

	^ LLVMAOTSliceLowering new
		  targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		  enableClusterInlining: true;
		  speculativeEpoch: 9;
		  picFeedback: callerPicMap;
		  picResolverBlock: [ :method | method == callee ifTrue: [ picMapOrNil ] ];
		  lowerMethod: caller
]

{ #category : 'helpers' }
LLVMAOTClusterTest >> irOf: caller calling: callee calleeSites: picMapOrNil [

	^ (self
		   artifactOf: caller
		   sites: (self siteIn: caller to: callee)
		   calling: callee
		   calleeSites: picMapOrNil) irString
]

{ #category : 'helpers' }
LLVMAOTClusterTest >> siteIn: caller to: callee [

	^ self siteIn: caller to: callee receiver: helperClass
]

{ #category : 'helpers' }
LLVMAOTClusterTest >> siteIn: caller to: callee receiver: aClass [

	^ self siteIn: caller to: callee receiver: aClass argument: nil flags: 0
]

{ #category : 'helpers' }
LLVMAOTClusterTest >> siteIn: caller to: callee receiver: aClass argument: anArgumentClassOrNil flags: flags [
	"The PIC map of caller with one entry: its first send with as many arguments as callee has, recorded with aClass as receiver. Flag 8 says that the class of the first argument is known, flag 4 that callee is a method of a generic function."

	| calleeBytes sendPc isQuick site |
	calleeBytes := LLVMAOTSpeculativeInliner extractBytecodesFrom: callee.
	isQuick := callee primitive between: 256 and: 519.
	sendPc := ((LLVMSistaDecoder decodeMethod: caller) instructions detect: [ :ins |
		           (ins opcode between: 96 and: 175) and: [ ins sendNumArgs = callee numArgs ] ]) pc.
	site := LLVMOrcPicSite fromPrimitiveTuple: {
			   sendPc.
			   callee numArgs.
			   (isQuick ifTrue: [ 2 ] ifFalse: [ 1 ]).
			   aClass basicIdentityHash.
			   (LLVMAOTFrameModel headerOopForMethod: callee).
			   (LLVMAOTRuntimeABI
				    fnv1a64ForHeaderOop: (LLVMAOTFrameModel headerOopForMethod: callee)
				    bytecodes: calleeBytes).
			   calleeBytes size.
			   (isQuick ifTrue: [ callee primitive ] ifFalse: [ 0 ]).
			   (LLVMAOTRuntimeABI literalHashForMethod: callee).
			   (anArgumentClassOrNil ifNil: [ 0 ] ifNotNil: [ :cls | cls basicIdentityHash ]).
			   0.
			   flags }.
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
LLVMAOTClusterTest >> testSendToSelfUsesTheKnownReceiverClassNotTheRecordedOne [
	"helper>>run: sends step: to self and saw only the first subclass there, but the caller has recorded the second. So the receiver is of the second one, and so must be the merged method."

	| subclasses |
	subclasses := #( LLVMAOTClusterTestHelperB LLVMAOTClusterTestHelperC ) collect: [ :name |
		              (helperClass << name package: 'LLVM-Orc-Tests-Temp') install ].
	#( 'step: x ^ x + 1000' 'step: x ^ x + 2000' 'run: x ^ self step: x'
	   'step ^ 1' 'step ^ 2' 'run: x ^ self step' )
		groupsOf: 3
		atATimeDo: [ :recordedSource :rightSource :calleeSource |
			| recorded right callee caller artifact |
			recorded := subclasses first >> (subclasses first compile: recordedSource).
			right := subclasses second >> (subclasses second compile: rightSource).
			callee := helperClass >> (helperClass compile: calleeSource).
			caller := helperClass >> (helperClass compile: 'call: o with: x ^ o run: x').
			artifact := self
				            artifactOf: caller
				            sites: (self siteIn: caller to: callee receiver: subclasses second)
				            calling: callee
				            calleeSites: (self siteIn: callee to: recorded receiver: subclasses first).
			self assertCollection: (self methodsMergedInto: artifact) hasSameElements: { callee. right }.
			self deny: (artifact irString includesSubstring:
					 ', ' , subclasses first basicIdentityHash asString , String lf) ]
]

{ #category : 'tests' }
LLVMAOTClusterTest >> testSendOfAGenericFunctionUsesTheKnownArgumentClass [
	"The argument chooses the method of a generic function. So the recorded method is merged only when the site recorded one argument class, and when that is not another class than the known one."

	| forInteger callee caller merged |
	self assert: SmallInteger basicIdentityHash equals: 1.
	[
	LLVMGenericDispatch for: #mix: on: helperClass when: { helperClass. SmallInteger } compile: 'mix: x ^ x + 1000'.
	LLVMGenericDispatch for: #mix: on: helperClass when: { helperClass. Character } compile: 'mix: x ^ x'.
	forInteger := LLVMGenericDispatch resolveStub: helperClass >> #mix: withArguments: { helperClass new. 5 }.
	callee := helperClass >> (helperClass compile: 'next: x ^ self mix: x').
	caller := helperClass >> (helperClass compile: 'call: x ^ self next: x').
	"Known class, recorded class, flags of the inner site (32 is a predicated method)"
	merged := {
		          { SmallInteger. SmallInteger. 12 }.
		          { nil. SmallInteger. 12 }.
		          { Character. SmallInteger. 12 }.
		          { SmallInteger. nil. 4 }.
		          { SmallInteger. SmallInteger. 44 } } collect: [ :row |
		| ir |
		ir := (self
			       artifactOf: caller
			       sites: (self
					        siteIn: caller
					        to: callee
					        receiver: helperClass
					        argument: row first
					        flags: (row first ifNil: [ 0 ] ifNotNil: [ 8 ]))
			       calling: callee
			       calleeSites: (self
					        siteIn: callee
					        to: forInteger
					        receiver: helperClass
					        argument: row second
					        flags: row third)) irString.
		ir includesSubstring: '@orc_cluster_2(' ].
	self assert: merged equals: #( true true false false false ) ] ensure: [
		LLVMGenericDispatch undefine: #mix: on: helperClass ]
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

{ #category : 'tests' }
LLVMAOTClusterTest >> testAMergedIntrinsicDependsOnTheMethodsOfBothClasses [
	"The merged code of these messages serves integers and floats, so it needs the stock method in both classes and must be retired when either one changes."

	{
		{ 'pick: x ^ x min: 3'. 'cmm_sf_'. 'min: aMagnitude ^ self < aMagnitude ifTrue: [ self ] ifFalse: [ aMagnitude ]'. 'min: x ^ super min: x'. #(  ) }.
		{ 'pick: x ^ x max: 3'. 'cmm_sf_'. 'max: aMagnitude ^ self > aMagnitude ifTrue: [ self ] ifFalse: [ aMagnitude ]'. 'max: x ^ super max: x'. #(  ) }.
		{ 'pick: x ^ x abs'. 'cabs_sf_'. 'abs ^ self <= 0.0 ifTrue: [ 0.0 - self ] ifFalse: [ self ]'. 'abs ^ super abs'. { SmallInteger lookupSelector: #negated } } } do: [ :row |
		| selector artifact |
		selector := SmallFloat64 compile: row third.
		[
		artifact := self artifactCalling: row first.
		self assert: (artifact irString includesSubstring: row second).
		self
			assertCollection: (self methodsMergedInto: artifact)
			hasSameElements: { helperClass >> #pick:. SmallInteger lookupSelector: selector. SmallFloat64 >> selector } , row fifth.
		SmallFloat64 compile: row fourth.
		self deny: ((self irCalling: row first) includesSubstring: row second) ] ensure: [
			SmallFloat64 removeSelector: selector ] ]
]

{ #category : 'tests' }
LLVMAOTClusterTest >> testReadingAnInstanceVariableThroughAQuickMethod [
	"The getter loads the slot behind the header. It is not merged for a class without such a slot."

	| callee caller ir lines |
	helperClass compile: 'second ^ second'.
	ir := self irCalling: 'next: x ^ self second'.
	self assert: (ir includesSubstring: 'call i1 @orc_cluster_1(').
	lines := ir lines asArray.
	self assert: ((lines at: (lines indexOf: 'cqp_1_ok:') + 3) endsWith: ', i64 16').

	callee := helperClass >> (helperClass compile: 'next: x ^ x second').
	caller := helperClass >> (helperClass compile: 'call: x ^ self next: x').
	ir := self
		      irOf: caller
		      calling: callee
		      calleeSites: (self siteIn: callee to: helperClass >> #second receiver: ByteString).
	self deny: (ir includesSubstring: '@orc_cluster_')
]

{ #category : 'tests' }
LLVMAOTClusterTest >> testQuickMethodsTellWhetherTheyAnswerAScratchObject [
	"A Point made in a merged callee is not in the heap. It may leave the callee through the return buffer, and nothing that can be it or hold it may leave in another way."

	| ir |
	ir := self irCalling: 'next: x ^ (x @ x) yourself'.
	self assert: (ir includesSubstring: '%ret_buf').

	helperClass compile: 'two ^ 2'.
	helperClass compile: 'ignore: aPoint ^ self two'.
	ir := self irCalling: 'next: x ^ self ignore: x @ x'.
	self assert: (ir includesSubstring: 'call i1 @orc_cluster_1(').

	ir := self irCalling: 'next: x ^ (Rectangle origin: x @ x corner: x @ x) origin == x'.
	self assert: (ir includesSubstring: 'call i1 @orc_cluster_1(').
	ir := self irCalling: 'next: x ^ (Rectangle origin: x @ x corner: x @ x) origin'.
	self deny: (ir includesSubstring: '@orc_cluster_1(')
]
