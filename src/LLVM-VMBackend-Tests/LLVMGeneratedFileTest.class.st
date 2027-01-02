"
How the generators of the VM build write their output files.
"
Class {
	#name : 'LLVMGeneratedFileTest',
	#superclass : 'TestCase',
	#category : 'LLVM-VMBackend-Tests',
	#package : 'LLVM-VMBackend-Tests'
}

{ #category : 'tests' }
LLVMGeneratedFileTest >> testAFileThatWouldNotChangeIsLeftAlone [
	"make compiles again what depends on a newer file. Modification times have a resolution of one second."

	self withDirectoryDo: [ :directory |
		| output time |
		output := directory / 'out.ll'.
		LLVMGeneratedFile write: 'the same' to: output.
		time := output modificationTime.
		(Delay forMilliseconds: 1100) wait.
		LLVMGeneratedFile write: 'the same' to: output.
		self assert: output modificationTime equals: time.
		LLVMGeneratedFile write: 'another' to: output.
		self deny: output modificationTime equals: time ]
]

{ #category : 'tests' }
LLVMGeneratedFileTest >> testAnUnreadableOldOutputIsReplaced [
	"A file left by a crash or a full disk need not be UTF-8. It must not stop the next build."

	| directory canonical output |
	directory := FileLocator temp / ('llvm_generated_' , UUID new asString).
	directory ensureCreateDirectory.
	[
		canonical := directory / 'canonical.ll'.
		output := directory / 'out.ll'.
		{
			LLVMPass1NativeCompilerTest -> [
			LLVMPass1NativeCompiler
				compileCanonicalFile: canonical
				arch: 'x86_64'
				os: 'linux'
				withJIT: false
				withAOT: false
				to: output ].
			LLVMPass1WasmCompilerTest -> [
			LLVMPass1WasmCompiler
				compileCanonicalFile: canonical
				address32: false
				withAOT: false
				to: output ].
			LLVMPass2StencilCompilerTest -> [ LLVMPass2StencilCompiler compileCanonicalFile: canonical target: 'x86_64' to: output ] } do: [ :each |
			| text |
			canonical ensureDelete.
			canonical writeStreamEncoded: 'utf8' do: [ :stream |
				stream nextPutAll: each key new miniCanonicalIr ].
			output binaryWriteStreamDo: [ :stream | stream nextPutAll: #[ 59 255 254 200 10 ] ].
			text := [ each value value ]
				        on: Error
				        do: [ :error | self fail: error description ].
			self assert: (output binaryReadStreamDo: [ :stream | stream contents ]) equals: text utf8Encoded ] ]
		ensure: [ directory ensureDeleteAll ]
]

{ #category : 'tests' }
LLVMGeneratedFileTest >> testNoOtherFileStaysInTheDirectory [
	"Neither after a file was written nor after an error. A directory cannot be replaced by a file."

	self withDirectoryDo: [ :directory |
		| namesIn |
		namesIn := [ (directory children collect: [ :each | each basename ]) sorted asArray ].
		#( 'first' 'second' ) do: [ :text |
			LLVMGeneratedFile write: text to: directory / 'out.ll'.
			self assert: (directory / 'out.ll') contents equals: text.
			self assert: namesIn value equals: #( 'out.ll' ) ].
		(directory / 'taken' / 'inside') ensureCreateDirectory.
		self should: [ LLVMGeneratedFile write: 'third' to: directory / 'taken' ] raise: Error.
		self assert: namesIn value equals: #( 'out.ll' 'taken' ).
		self assert: (directory / 'taken' / 'inside') exists ]
]

{ #category : 'helpers' }
LLVMGeneratedFileTest >> withDirectoryDo: aBlock [

	| directory |
	directory := FileLocator temp / ('llvm_generated_' , UUID new asString).
	directory ensureCreateDirectory.
	[ aBlock value: directory ] ensure: [ directory ensureDeleteAll ]
]
