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
