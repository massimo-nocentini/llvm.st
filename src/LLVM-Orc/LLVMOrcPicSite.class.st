"
I am an immutable-like value object representing a single Pass 2 polymorphic inline cache (PIC) send site reported by `LLVMOrcPlugin>>primitivePicProfileFor:`.

Each site records its 0-based bytecode offset (`bcOff`), argument count (`nargs`), cache state (`0` = empty, `1` = monomorphic pure Smalltalk, `2` = monomorphic quick primitive, `3` = monomorphic C primitive, `4` = polymorphic/megamorphic), Spur64 receiver `classIndex`, and monomorphic callee identity (`calleeHeaderOop`, `calleeHash`, `calleeBcLen`, `calleePrimIdx`), plus an optional lazily resolved `CompiledMethod` (`resolvedCalleeMethod`).
"
Class {
	#name : 'LLVMOrcPicSite',
	#superclass : 'Object',
	#instVars : [
		'bcOff',
		'nargs',
		'state',
		'rcvrClassIdx',
		'calleeHeaderOop',
		'calleeHash',
		'calleeBcLen',
		'calleePrimIdx',
		'calleeLitHash',
		'resolvedCalleeMethod'
	],
	#category : 'LLVM-Orc',
	#package : 'LLVM-Orc'
}

{ #category : 'instance creation' }
LLVMOrcPicSite class >> fromPrimitiveTuple: anArray [

	(anArray isArray and: [ anArray size >= 8 ]) ifFalse: [
		LLVMOrcError signal:
			'Invalid PIC site tuple (expected 8-element Array, got ' , anArray printString , ')' ].
	^ self new
		  initializeFromTuple: anArray;
		  yourself
]

{ #category : 'comparing' }
LLVMOrcPicSite >> = anObject [

	self == anObject ifTrue: [ ^ true ].
	self class == anObject class ifFalse: [ ^ false ].
	^ bcOff = anObject bcOff and: [
		  nargs = anObject nargs and: [
			  state = anObject state and: [
				  rcvrClassIdx = anObject rcvrClassIdx and: [
					  calleeHeaderOop = anObject calleeHeaderOop and: [
						  calleeHash = anObject calleeHash and: [
							  calleeBcLen = anObject calleeBcLen and: [
								  calleePrimIdx = anObject calleePrimIdx and: [
									  self calleeLitHash = anObject calleeLitHash ] ] ] ] ] ] ] ]
]

{ #category : 'converting' }
LLVMOrcPicSite >> asDictionary [

	^ Dictionary new
		  at: #bcOff put: bcOff;
		  at: #nargs put: nargs;
		  at: #state put: state;
		  at: #stateName put: self stateName;
		  at: #rcvrClassIdx put: rcvrClassIdx;
		  at: #calleeHeaderOop put: calleeHeaderOop;
		  at: #calleeHash put: calleeHash;
		  at: #calleeBcLen put: calleeBcLen;
		  at: #calleePrimIdx put: calleePrimIdx;
		  at: #calleeLitHash put: self calleeLitHash;
		  at: #resolvedCalleeMethod put: resolvedCalleeMethod;
		  yourself
]

{ #category : 'accessing' }
LLVMOrcPicSite >> bcOff [

	^ bcOff
]

{ #category : 'accessing' }
LLVMOrcPicSite >> calleeBcLen [

	^ calleeBcLen
]

{ #category : 'accessing' }
LLVMOrcPicSite >> calleeHash [

	^ calleeHash
]

{ #category : 'accessing' }
LLVMOrcPicSite >> calleeHeaderOop [

	^ calleeHeaderOop
]

{ #category : 'accessing' }
LLVMOrcPicSite >> calleeMethodKey [
	"Answer the 3-element VM registry key { calleeHeaderOop. calleeHash. calleeBcLen } for a populated monomorphic callee, or nil."

	(self isMonomorphic and: [
		 calleeHeaderOop notNil and: [
			 calleeHeaderOop ~= 0 and: [ calleeBcLen notNil and: [ calleeBcLen > 0 ] ] ] ])
		ifFalse: [ ^ nil ].
	^ { calleeHeaderOop. calleeHash. calleeBcLen }
]

{ #category : 'accessing' }
LLVMOrcPicSite >> calleeLitHash [

	^ calleeLitHash ifNil: [ 0 ]
]

{ #category : 'accessing' }
LLVMOrcPicSite >> calleePrimIdx [

	^ calleePrimIdx
]

{ #category : 'comparing' }
LLVMOrcPicSite >> hash [

	^ ((((((bcOff hash bitXor: nargs hash) bitXor: state hash)
		      bitXor: rcvrClassIdx hash) bitXor: calleeHash hash)
		    bitXor: calleeBcLen hash) bitXor: calleePrimIdx hash)
		  bitXor: self calleeLitHash hash
]

{ #category : 'initialization' }
LLVMOrcPicSite >> initializeFromTuple: anArray [

	bcOff := anArray at: 1.
	nargs := anArray at: 2.
	state := anArray at: 3.
	rcvrClassIdx := anArray at: 4.
	calleeHeaderOop := anArray at: 5.
	calleeHash := anArray at: 6.
	calleeBcLen := anArray at: 7.
	calleePrimIdx := anArray at: 8.
	calleeLitHash := anArray size >= 9
		                 ifTrue: [ (anArray at: 9) ifNil: [ 0 ] ]
		                 ifFalse: [ 0 ].
	resolvedCalleeMethod := nil
]

{ #category : 'testing' }
LLVMOrcPicSite >> isEmpty [

	^ state = 0
]

{ #category : 'testing' }
LLVMOrcPicSite >> isMonomorphic [

	^ state between: 1 and: 3
]

{ #category : 'testing' }
LLVMOrcPicSite >> isMonomorphicPrimitive [

	^ state = 3
]

{ #category : 'testing' }
LLVMOrcPicSite >> isMonomorphicPure [

	^ state = 1
]

{ #category : 'testing' }
LLVMOrcPicSite >> isMonomorphicQuick [

	^ state = 2
]

{ #category : 'testing' }
LLVMOrcPicSite >> isPolymorphic [

	^ state = 4
]

{ #category : 'testing' }
LLVMOrcPicSite >> isPopulated [

	^ self isMonomorphic or: [ self isPolymorphic ]
]

{ #category : 'accessing' }
LLVMOrcPicSite >> nargs [

	^ nargs
]

{ #category : 'printing' }
LLVMOrcPicSite >> printOn: aStream [

	super printOn: aStream.
	aStream
		nextPut: $(;
		nextPutAll: 'bcOff=';
		print: bcOff;
		nextPutAll: ' nargs=';
		print: nargs;
		nextPutAll: ' state=';
		nextPutAll: self stateName asString.
	self isMonomorphic ifTrue: [
		aStream
			nextPutAll: ' rcvrClassIdx=';
			print: rcvrClassIdx.
		(calleePrimIdx notNil and: [ calleePrimIdx > 0 ]) ifTrue: [
			aStream
				nextPutAll: ' prim=';
				print: calleePrimIdx ].
		resolvedCalleeMethod
			ifNotNil: [ :cm |
				aStream
					nextPutAll: ' callee=';
					nextPutAll: (cm methodClass ifNil: [ '?' ] ifNotNil: [ :c | c name asString ]);
					nextPutAll: '>>#';
					nextPutAll: (cm selector ifNil: [ '?' ]) asString ]
			ifNil: [
				(calleeHash notNil and: [ calleeHash ~= 0 ]) ifTrue: [
					aStream
						nextPutAll: ' calleeHash=';
						nextPutAll: (LLVMAOTRuntimeABI hex64: calleeHash) ] ] ].
	aStream nextPut: $)
]

{ #category : 'accessing' }
LLVMOrcPicSite >> rcvrClassIdx [

	^ rcvrClassIdx
]

{ #category : 'resolving' }
LLVMOrcPicSite >> resolveCalleeUsing: anEngine [
	"Lazily resolve and cache the target CompiledMethod via anEngine when this site is monomorphic."

	resolvedCalleeMethod ifNotNil: [ ^ resolvedCalleeMethod ].
	self calleeMethodKey ifNil: [ ^ nil ].
	resolvedCalleeMethod := anEngine
		                        resolveCompiledMethodForHeader: calleeHeaderOop
		                        hash: calleeHash
		                        bcLen: calleeBcLen
		                        litHash: self calleeLitHash.
	^ resolvedCalleeMethod
]

{ #category : 'accessing' }
LLVMOrcPicSite >> resolvedCalleeMethod [

	^ resolvedCalleeMethod
]

{ #category : 'accessing' }
LLVMOrcPicSite >> resolvedCalleeMethod: aCompiledMethodOrNil [

	resolvedCalleeMethod := aCompiledMethodOrNil
]

{ #category : 'accessing' }
LLVMOrcPicSite >> state [

	^ state
]

{ #category : 'accessing' }
LLVMOrcPicSite >> stateName [

	state = 0 ifTrue: [ ^ #empty ].
	state = 1 ifTrue: [ ^ #monoPure ].
	state = 2 ifTrue: [ ^ #monoQuick ].
	state = 3 ifTrue: [ ^ #monoPrim ].
	state = 4 ifTrue: [ ^ #poly ].
	^ #unknown
]
