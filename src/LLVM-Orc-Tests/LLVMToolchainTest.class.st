"
I verify how `LLVMToolchain` finds the LLVM tools, lowers modules and runs programs, and what it says when that fails.
"
Class {
	#name : 'LLVMToolchainTest',
	#superclass : 'TestCase',
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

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
