"
I represent a live-editable VM primitive override installed into the running `pharo-vm` via `LLVMOrcPlugin` (ABI v3).

I support both numbered primitives (`register_numbered_primitive`) and named plugin/SIMD primitives (`register_named_primitive`), and provide one-click `#revert` to restore the exact original VM primitive function pointer and flush VM primitive caches.
"
Class {
	#name : 'LLVMOrcPrimitiveOverride',
	#superclass : 'Object',
	#instVars : [
		'engine',
		'unit',
		'kind',
		'primitiveNumber',
		'moduleName',
		'primitiveName',
		'symbolName',
		'irString',
		'valid'
	],
	#category : 'LLVM-Orc',
	#package : 'LLVM-Orc'
}

{ #category : 'instance creation' }
LLVMOrcPrimitiveOverride class >> engine: anEngine unit: aCodeUnit named: primNameString module: modNameString symbol: symNameString ir: irString [

	^ self new
		  initializeEngine: anEngine
		  unit: aCodeUnit
		  kind: #named
		  primitiveNumber: nil
		  moduleName: modNameString asString
		  primitiveName: primNameString asString
		  symbolName: symNameString asString
		  ir: irString;
		  yourself
]

{ #category : 'instance creation' }
LLVMOrcPrimitiveOverride class >> engine: anEngine unit: aCodeUnit numbered: primIndexInteger symbol: symNameString ir: irString [

	^ self new
		  initializeEngine: anEngine
		  unit: aCodeUnit
		  kind: #numbered
		  primitiveNumber: primIndexInteger
		  moduleName: nil
		  primitiveName: nil
		  symbolName: symNameString asString
		  ir: irString;
		  yourself
]

{ #category : 'accessing' }
LLVMOrcPrimitiveOverride >> displayName [

	kind == #numbered ifTrue: [
		^ 'primitive #' , primitiveNumber asString , ' -> @' , symbolName ].
	^ moduleName , '>>' , primitiveName , ' -> @' , symbolName
]

{ #category : 'accessing' }
LLVMOrcPrimitiveOverride >> engine [

	^ engine
]

{ #category : 'initialization' }
LLVMOrcPrimitiveOverride >> initializeEngine: anEngine unit: aCodeUnit kind: kindSym primitiveNumber: primNumOrNil moduleName: modNameOrNil primitiveName: primNameOrNil symbolName: symName ir: irStr [

	engine := anEngine.
	unit := aCodeUnit.
	kind := kindSym.
	primitiveNumber := primNumOrNil.
	moduleName := modNameOrNil.
	primitiveName := primNameOrNil.
	symbolName := symName.
	irString := irStr.
	valid := true
]

{ #category : 'accessing' }
LLVMOrcPrimitiveOverride >> irString [

	^ irString
]

{ #category : 'testing' }
LLVMOrcPrimitiveOverride >> isNamed [

	^ kind == #named
]

{ #category : 'testing' }
LLVMOrcPrimitiveOverride >> isNumbered [

	^ kind == #numbered
]

{ #category : 'testing' }
LLVMOrcPrimitiveOverride >> isValid [

	^ valid == true and: [ unit notNil and: [ unit isValid ] ]
]

{ #category : 'accessing' }
LLVMOrcPrimitiveOverride >> key [

	kind == #numbered ifTrue: [ ^ { #numbered. primitiveNumber } ].
	^ { #named. moduleName. primitiveName }
]

{ #category : 'accessing' }
LLVMOrcPrimitiveOverride >> kind [

	^ kind
]

{ #category : 'lifecycle' }
LLVMOrcPrimitiveOverride >> markReverted [

	valid := false
]

{ #category : 'accessing' }
LLVMOrcPrimitiveOverride >> moduleName [

	^ moduleName
]

{ #category : 'accessing' }
LLVMOrcPrimitiveOverride >> primitiveName [

	^ primitiveName
]

{ #category : 'accessing' }
LLVMOrcPrimitiveOverride >> primitiveNumber [

	^ primitiveNumber
]

{ #category : 'printing' }
LLVMOrcPrimitiveOverride >> printOn: aStream [

	super printOn: aStream.
	aStream
		nextPut: $(;
		nextPutAll: self displayName;
		nextPutAll: (self isValid
				 ifTrue: [ ', live' ]
				 ifFalse: [ ', reverted' ]);
		nextPut: $)
]

{ #category : 'lifecycle' }
LLVMOrcPrimitiveOverride >> revert [
	"One-click revert: unregister this live primitive override and retire its ORC code unit. Idempotent and ignores stale/superseded overrides."

	self isValid ifFalse: [ ^ false ].
	^ engine revertPrimitiveOverride: self
]

{ #category : 'accessing' }
LLVMOrcPrimitiveOverride >> symbolName [

	^ symbolName
]

{ #category : 'accessing' }
LLVMOrcPrimitiveOverride >> unit [

	^ unit
]
