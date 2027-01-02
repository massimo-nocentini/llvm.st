"
I find the files of a real build of the LLVM-IR virtual machine, for the tests that need them. Each test skips when I answer nil, so that it does not pass without checking anything.

The environment variables below come first. A variable that names a missing file is an error.
- `LLVMIR_CANONICAL_LL`: `canonical.ll`; the other files of that build are next to it
- `LLVMIR_INTERP_C`: the `interp.c` that VMMaker generates
- `PHARO_VM_REPO_ROOT`: a pharo-vm checkout, in which I look for builds
"
Class {
	#name : 'LLVMVMBuildFiles',
	#superclass : 'Object',
	#category : 'LLVM-VMBackend-Tests',
	#package : 'LLVM-VMBackend-Tests'
}

{ #category : 'accessing' }
LLVMVMBuildFiles class >> canonicalLl [

	^ self fileNamedBy: 'LLVMIR_CANONICAL_LL' orIn: #( 'build-llvmir-hybrid/llvmir/canonical.ll'
	     'build/stack-llvm-jit-aot/llvmir/canonical.ll' 'build/stack-llvm/llvmir/canonical.ll'
	     'build/llvmir/canonical.ll' 'build-wasm/cmake/llvmir/canonical.ll' )
]

{ #category : 'private' }
LLVMVMBuildFiles class >> environmentAt: aName [

	^ (OSEnvironment current at: aName ifAbsent: [ '' ]) ifEmpty: [ nil ]
]

{ #category : 'private' }
LLVMVMBuildFiles class >> fileNamedBy: aVariable orIn: relativePaths [

	| root |
	(self environmentAt: aVariable) ifNotNil: [ :path |
		^ path asFileReference isFile
			  ifTrue: [ path asFileReference ]
			  ifFalse: [ self error: aVariable , ' names a missing file: ' , path ] ].
	root := self repositoryRoot ifNil: [ ^ nil ].
	^ (relativePaths collect: [ :each | root resolveString: each ])
		  detect: [ :each | each isFile ]
		  ifNone: [ nil ]
]

{ #category : 'accessing' }
LLVMVMBuildFiles class >> interpC [

	^ self fileNamedBy: 'LLVMIR_INTERP_C' orIn: #( 'build-stackvm/generated/64/vm/src/interp.c'
	     'build-wasm/host/generated/64/vm/src/interp.c' 'build/build/generated/64/vm/src/interp.c'
	     'build/generated/64/vm/src/interp.c' 'build-wasm/vmmaker/stackvm/generated/64/vm/src/interp.c' )
]

{ #category : 'accessing' }
LLVMVMBuildFiles class >> repositoryRoot [

	^ (self environmentAt: 'PHARO_VM_REPO_ROOT')
		  ifNotNil: [ :path |
			  (self repositoryRootFrom: { path } relativeTo: FileLocator workingDirectory asFileReference)
				  ifNil: [ self error: 'PHARO_VM_REPO_ROOT names no pharo-vm checkout: ' , path ] ]
		  ifNil: [
			  self
				  repositoryRootFrom: #( '.' '..' '../../..' '../pharo-vm' '../../pharo-vm' )
				  relativeTo: FileLocator workingDirectory asFileReference ]
]

{ #category : 'private' }
LLVMVMBuildFiles class >> repositoryRootFrom: paths relativeTo: aDirectory [

	^ (paths collect: [ :each | aDirectory resolveString: each ])
		  detect: [ :each | (each / 'src' / 'llvmir' / 'src' / 'runtime_bridge.inc') isFile ]
		  ifNone: [ nil ]
]
