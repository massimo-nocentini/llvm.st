"
I verify the rules for sends that Pass 3 lowers without a method lookup.
"
Class {
	#name : 'LLVMAOTKnownSendTest',
	#superclass : 'TestCase',
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'tests' }
LLVMAOTKnownSendTest >> testCompatibleTypes [
	"The kinds are those of LLVMAOTRuntimeABI class>>knownSendKinds. An unknown type (nil) is always allowed, because the emitted code tests it."

	| rows |
	rows := {
		        { 0. 'ByteString'. #( 'SmallInteger' ). true }.
		        { 0. 'Array'. { nil }. false }.
		        { 1. 'WordArray'. { nil }. true }.
		        { 1. 'Array'. #( 'SmallFloat64' ). false }.
		        { 2. 'Array'. #( 'SmallInteger' 'SmallFloat64' ). true }.
		        { 2. 'ByteArray'. #( 'SmallInteger' 'SmallFloat64' ). false }.
		        { 3. 'ByteString'. { 'SmallInteger'. nil }. true }.
		        { 4. 'SmallFloat64'. { nil }. false }.
		        { 5. 'SmallFloat64'. { nil }. true }.
		        { 6. 'SmallFloat64'. #( 'SmallInteger' ). false }.
		        { 7. 'SmallInteger'. #( 'SmallInteger' 'SmallFloat64' ). false }.
		        { 8. 'SmallInteger'. #(  ). false }.
		        { 9. 'SmallInteger'. #(  ). true }.
		        { 10. 'SmallFloat64'. #(  ). false }.
		        { 11. nil. #(  ). false } }.
	rows do: [ :row |
		self
			assert: (LLVMAOTKnownSendEmitter isKind: row first compatibleWithRcvrType: row second argTypes: row third)
			equals: row fourth ]
]

{ #category : 'tests' }
LLVMAOTKnownSendTest >> testEveryTypeAloneIsCompatibleWithTheRightKinds [
	"Each row has the kind, the types that its receiver can have when the arguments are not known, and the types that each argument can have when the receiver is not known. nil is always right."

	| types isCompatible |
	types := #( 'SmallInteger' 'SmallFloat64' 'Array' 'ByteArray' 'ByteString' 'WordArray' 'Float32Array' 'Float64Array' ).
	isCompatible := [ :kind :rcvrType :argTypes |
		                LLVMAOTKnownSendEmitter isKind: kind compatibleWithRcvrType: rcvrType argTypes: argTypes ].
	#(
		#( 0 #( 'ByteArray' 'ByteString' ) #( 'SmallInteger' ) )
		#( 1 #( 'Array' 'ByteArray' 'ByteString' 'WordArray' ) #( 'SmallInteger' ) )
		#( 2 #( 'Array' 'ByteArray' 'ByteString' 'WordArray' ) #( 'SmallInteger' )
		   #( 'SmallInteger' 'SmallFloat64' 'Array' 'ByteArray' 'ByteString' 'WordArray' 'Float32Array' 'Float64Array' ) )
		#( 3 #( 'ByteArray' 'ByteString' ) #( 'SmallInteger' ) #( 'SmallInteger' ) )
		#( 4 #( 'SmallInteger' ) #( 'SmallInteger' ) )
		#( 5 #( 'SmallInteger' 'SmallFloat64' ) #( 'SmallInteger' 'SmallFloat64' ) )
		#( 6 #( 'SmallInteger' 'SmallFloat64' ) #( 'SmallInteger' 'SmallFloat64' ) )
		#( 7 #( 'SmallInteger' ) #( 'SmallInteger' ) #( 'SmallInteger' ) )
		#( 8 #( 'SmallFloat64' ) )
		#( 9 #( 'SmallInteger' 'SmallFloat64' ) )
		#( 10 #( 'SmallInteger' ) ) ) do: [ :row |
		| unknownArgs |
		unknownArgs := Array new: row size - 2.
		self assert: unknownArgs size equals: (LLVMAOTRuntimeABI knownSendKinds at: row first + 1) value value.
		self
			assert: (types select: [ :type | isCompatible value: row first value: type value: unknownArgs ])
			equals: row second.
		unknownArgs withIndexDo: [ :ignored :i |
			self
				assert: (types select: [ :type |
						 isCompatible value: row first value: nil value: (unknownArgs copy at: i put: type; yourself) ])
				equals: (row at: i + 2) ] ]
]
