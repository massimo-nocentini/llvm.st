"
I represent an LLVM IR compilation unit (module) holding target metadata, external function/global declarations, `LLVMFunction` definitions, and named/numbered metadata nodes (`!llvmir.aot.entries`).

Call `#printIR` to serialize me deterministically to textual LLVM IR (`.ll`) via `LLVMIRPrinter`.
"
Class {
	#name : 'LLVMModule',
	#superclass : 'Object',
	#instVars : [
		'name',
		'context',
		'targetDataLayout',
		'targetTriple',
		'declarations',
		'declaredNames',
		'declaredCallingConvs',
		'declaredTypes',
		'globals',
		'globalNames',
		'functions',
		'namedMetadata',
		'likelyBranchWeightsId',
		'unlikelyBranchWeightsId',
		'tbaaRootId',
		'tbaaVmHotStateId',
		'tbaaStackFrameId',
		'tbaaSpurHeaderId',
		'tbaaSpurPayloadId',
		'tbaaSpurMethodLiteralId',
		'unpredictableMetadataId',
		'invariantLoadMetadataId',
		'preserveMostColdHelpers'
	],
	#category : 'LLVM-IR',
	#package : 'LLVM-IR'
}

{ #category : 'instance creation' }
LLVMModule class >> named: aNameString [

	^ self new
		  name: aNameString;
		  yourself
]

{ #category : 'printed lines' }
LLVMModule class >> symbolNameInLine: aLine [
	"The name of the first global symbol in a printed line, without its @ and its quotes, or nil."

	| start stop |
	start := (aLine indexOf: $@) + 1.
	start = 1 ifTrue: [ ^ nil ].
	(aLine at: start ifAbsent: [ ^ nil ]) = $" ifTrue: [
		stop := aLine indexOf: $" startingAt: start + 1.
		^ aLine copyFrom: start + 1 to: (stop = 0 ifTrue: [ aLine size ] ifFalse: [ stop - 1 ]) ].
	stop := start.
	[ stop <= aLine size and: [ (aLine at: stop) isAlphaNumeric or: [ '$_.-' includes: (aLine at: stop) ] ] ]
		whileTrue: [ stop := stop + 1 ].
	^ aLine copyFrom: start to: stop - 1
]

{ #category : 'printed lines' }
LLVMModule class >> remapMetadataReferencesIn: aString using: idMap [
	"Replace every `!n` outside double quotes by `!` and the id that idMap has for n. Ids without an entry stay."

	| in previous isQuoted |
	(idMap isEmpty or: [ (aString includes: $!) not ]) ifTrue: [ ^ aString ].
	in := aString readStream.
	previous := $ .
	isQuoted := false.
	^ String new: aString size + 8 streamContents: [ :out |
		  [ in atEnd ] whileFalse: [
			  | ch |
			  ch := in next.
			  out nextPut: ch.
			  ch = $" ifTrue: [ isQuoted := isQuoted not ].
			  (ch = $! and: [
				   isQuoted not and: [
					   (previous isAlphaNumeric or: [ '_.$' includes: previous ]) not and: [
						   in atEnd not and: [ in peek isDigit ] ] ] ]) ifTrue: [
				  | id |
				  id := 0.
				  [ in atEnd not and: [ in peek isDigit ] ] whileTrue: [
					  ch := in next.
					  id := id * 10 + ch digitValue ].
				  out print: (idMap at: id ifAbsent: [ id ]) ].
			  previous := ch ] ]
]

{ #category : 'metadata' }
LLVMModule >> addAotEntryNamed: fnNameString headerOopHex: headerHexString fnv1a64Hex: hashHexString bcLen: bcLenInteger [
	"Emit the exact `!llvmir.aot.entries` module metadata contract expected by LLVMOrcPlugin."

	| nodeContent nodeId existing |
	nodeContent := String streamContents: [ :s |
		               s
			               nextPutAll: '!{!"';
			               nextPutAll: (LLVMIRPrinter escapeIRString: fnNameString);
			               nextPutAll: '", !"';
			               nextPutAll: (LLVMIRPrinter escapeIRString: headerHexString);
			               nextPutAll: '", !"';
			               nextPutAll: (LLVMIRPrinter escapeIRString: hashHexString);
			               nextPutAll: '", i32 ';
			               print: bcLenInteger;
			               nextPut: $} ].
	nodeId := self addMetadataNode: nodeContent.
	existing := self namedMetadataAssociationAt: 'llvmir.aot.entries'.
	existing
		ifNil: [
			namedMetadata add:
				'llvmir.aot.entries' -> (OrderedCollection with: nodeId) ]
		ifNotNil: [ existing value add: nodeId ].
	^ nodeId
]

{ #category : 'metadata' }
LLVMModule >> addAotSpeculativeEpoch: anEpochInteger [
	"Emit the exact `!llvmir.aot.speculative` module metadata contract expected by LLVMOrcPlugin for epoch-guarded speculative units."

	| nodeId existing |
	nodeId := self addMetadataNode: '!{i64 ' , anEpochInteger asString , '}'.
	existing := self namedMetadataAssociationAt: 'llvmir.aot.speculative'.
	existing
		ifNil: [
			namedMetadata add:
				'llvmir.aot.speculative' -> (OrderedCollection with: nodeId) ]
		ifNotNil: [ existing value add: nodeId ].
	^ nodeId
]

{ #category : 'coroutines' }
LLVMModule >> addAsyncFunctionPointerNamed: aGlobalName for: aFunctionOrName contextSize: bytesInteger [
	"Define the variable that stands for an async coroutine, and answer it: the distance from itself to the function, and
	the size of the async context. Coroutine splitting adds the size of the frame to that, so a caller reads it from here.
	It is no constant, or LLVM would fold such a load to the size from before the splitting."

	| function pointer |
	(bytesInteger isInteger and: [ bytesInteger >= 0 ]) ifFalse: [
		self error: 'The size of the async context must be 0 or more, got ' , bytesInteger printString ].
	function := LLVMValue
		            global: (aFunctionOrName isString ifTrue: [ aFunctionOrName ] ifFalse: [ aFunctionOrName name ])
		            type: LLVMType ptr.
	pointer := LLVMValue global: aGlobalName type: LLVMType ptr.
	self addRawGlobalLine: pointer irOperand , ' = global <{ i32, i32 }> <{ i32 trunc (i64 sub (i64 ptrtoint (ptr ' , function irOperand
		, ' to i64), i64 ptrtoint (ptr ' , pointer irOperand , ' to i64)) to i32), i32 ' , bytesInteger asString , ' }>'.
	^ pointer
]

{ #category : 'metadata' }
LLVMModule >> addBranchWeightsLikely: trueWeight unlikely: falseWeight [
	"Register a `!{!""branch_weights"", i32 trueWeight, i32 falseWeight}` metadata node and return its 0-based id."

	^ self addMetadataNode: (String streamContents: [ :s |
		   s
			   nextPutAll: '!{!"branch_weights", i32 ';
			   print: trueWeight;
			   nextPutAll: ', i32 ';
			   print: falseWeight;
			   nextPut: $} ])
]

{ #category : 'metadata' }
LLVMModule >> addLoopMetadataUnroll: unrollCountOrNil vectorize: vectorizeBool [
	"Register an LLVM 23 distinct self-referencing loop metadata node `!N = distinct !{!N, ...}` and return N.
	The vectorize hint is its name alone: LLVM 24 (the clang of Emscripten) refuses the form with `i1 true`."

	| childIds |
	childIds := OrderedCollection new.
	unrollCountOrNil ifNotNil: [ :k |
		k > 0 ifTrue: [
			childIds add: (self addMetadataNode:
				 '!{!"llvm.loop.unroll.count", i32 ' , k asString , '}') ] ].
	vectorizeBool == true ifTrue: [
		childIds add: (self addMetadataNode:
			 '!{!"llvm.loop.vectorize.enable"}') ].
	^ context addMetadataNodeWithIdBlock: [ :loopId |
		  String streamContents: [ :s |
			  s
				  nextPutAll: 'distinct !{!';
				  print: loopId.
			  childIds do: [ :cid |
				  s
					  nextPutAll: ', !';
					  print: cid ].
			  s nextPut: $} ] ]
]

{ #category : 'metadata' }
LLVMModule >> addMetadataNode: aContentString [

	^ context addMetadataNode: aContentString
]

{ #category : 'metadata' }
LLVMModule >> addNamedMetadata: aNameString nodeIds: anIntegerCollection [

	| existing |
	existing := self namedMetadataAssociationAt: aNameString.
	existing
		ifNil: [
			namedMetadata add: aNameString -> anIntegerCollection asOrderedCollection ]
		ifNotNil: [ existing value addAll: anIntegerCollection ].
	^ existing
]

{ #category : 'metadata - dwarf' }
LLVMModule >> addUniqueNamedMetadata: aNameString nodeId: aNodeIdInteger [

	| existing |
	existing := self namedMetadataAssociationAt: aNameString.
	existing
		ifNil: [
			namedMetadata add: aNameString -> (OrderedCollection with: aNodeIdInteger) ]
		ifNotNil: [
			(existing value includes: aNodeIdInteger) ifFalse: [
				existing value add: aNodeIdInteger ] ].
	^ aNodeIdInteger
]

{ #category : 'metadata - dwarf' }
LLVMModule >> addDwarfFileNamed: filenameString directory: directoryString [
	"Register (deduplicated) a `!DIFile(filename: ""..."", directory: ""..."")` node and return its 0-based id."

	| safeFile safeDir |
	safeFile := (filenameString isNil or: [ filenameString asString isEmpty ])
		            ifTrue: [ 'module.ks' ]
		            ifFalse: [ filenameString asString ].
	safeDir := (directoryString isNil or: [ directoryString asString isEmpty ])
		           ifTrue: [ '.' ]
		           ifFalse: [ directoryString asString ].
	^ self ensureMetadataNode: (String streamContents: [ :s |
		   s
			   nextPutAll: '!DIFile(filename: "';
			   nextPutAll: (LLVMIRPrinter escapeIRString: safeFile);
			   nextPutAll: '", directory: "';
			   nextPutAll: (LLVMIRPrinter escapeIRString: safeDir);
			   nextPutAll: '")' ])
]

{ #category : 'functions' }
LLVMModule >> defineFunction: aNameString returnType: aReturnType paramTypes: aParamTypesArray do: aBlock [
	"Answer the new function. Its parameters are p1, p2 and so on. The block gets a builder that stands in the first basic
	block, and if it wants the function."

	| function builder |
	function := self
		            defineFunction: aNameString
		            returnType: aReturnType
		            paramTypes: aParamTypesArray
		            paramNames: ((1 to: aParamTypesArray size) collect: [ :i | 'p' , i asString ]).
	builder := LLVMIRBuilder new.
	builder positionAtEnd: (function appendBlock: 'entry').
	aBlock cull: builder cull: function.
	^ function
]

{ #category : 'coroutines' }
LLVMModule >> definesAsyncFunctionPointer: aGlobal [

	^ globals anySatisfy: [ :each | each beginsWith: aGlobal irOperand , ' = global <{ i32, i32 }> ' ]
]

{ #category : 'metadata - dwarf' }
LLVMModule >> enableDwarfCompileUnitFileId: fileId producer: producerString isOptimized: optBool [
	"Register DWARF v4 / Debug Info v3 module flags and a deduplicated `distinct !DICompileUnit(...)` under `!llvm.dbg.cu`, returning the compile unit's 0-based metadata id."

	| dwarfVerId dbgVerId cuContent cuId |
	dwarfVerId := self ensureMetadataNode: '!{i32 7, !"Dwarf Version", i32 4}'.
	dbgVerId := self ensureMetadataNode: '!{i32 2, !"Debug Info Version", i32 3}'.
	self addUniqueNamedMetadata: 'llvm.module.flags' nodeId: dwarfVerId.
	self addUniqueNamedMetadata: 'llvm.module.flags' nodeId: dbgVerId.
	cuContent := String streamContents: [ :s |
		             s
			             nextPutAll: 'distinct !DICompileUnit(language: DW_LANG_C, file: !';
			             print: fileId;
			             nextPutAll: ', producer: "';
			             nextPutAll: (LLVMIRPrinter escapeIRString: (producerString ifNil: [ 'llvm.st' ]));
			             nextPutAll: '", isOptimized: ';
			             nextPutAll: (optBool == true ifTrue: [ 'true' ] ifFalse: [ 'false' ]);
			             nextPutAll: ', runtimeVersion: 0, emissionKind: FullDebug)' ].
	cuId := self ensureMetadataNode: cuContent.
	self addUniqueNamedMetadata: 'llvm.dbg.cu' nodeId: cuId.
	^ cuId
]

{ #category : 'metadata - dwarf' }
LLVMModule >> ensureDwarfBasicTypeNamed: nameString sizeBits: bits encoding: dwarfAteString [
	"Register (deduplicated) a `!DIBasicType(...)` node and return its 0-based id."

	^ self ensureMetadataNode: (String streamContents: [ :s |
		   s
			   nextPutAll: '!DIBasicType(name: "';
			   nextPutAll: (LLVMIRPrinter escapeIRString: nameString);
			   nextPutAll: '", size: ';
			   print: bits;
			   nextPutAll: ', encoding: ';
			   nextPutAll: dwarfAteString asString;
			   nextPut: $) ])
]

{ #category : 'metadata - dwarf' }
LLVMModule >> ensureDwarfDoubleType [

	^ self
		  ensureDwarfBasicTypeNamed: 'double'
		  sizeBits: 64
		  encoding: 'DW_ATE_float'
]

{ #category : 'metadata - dwarf' }
LLVMModule >> addDwarfSubroutineTypeIds: typeIdCollection [
	"Register (deduplicated) a `!DISubroutineType(types: !{...})` node and return its 0-based id."

	^ self ensureMetadataNode: (String streamContents: [ :s |
		   s nextPutAll: '!DISubroutineType(types: !{'.
		   typeIdCollection withIndexDo: [ :tid :idx |
			   idx > 1 ifTrue: [ s nextPutAll: ', ' ].
			   tid
				   ifNil: [ s nextPutAll: 'null' ]
				   ifNotNil: [
					   s
						   nextPut: $!;
						   print: tid ] ].
		   s nextPutAll: '})' ])
]

{ #category : 'metadata - dwarf' }
LLVMModule >> addDwarfSubprogramNamed: nameString linkageName: linkageNameOrNil fileId: fileId line: lineInt typeId: subTypeId unitId: cuId isLocal: isLocalBool isOptimized: isOptBool [
	"Register a `distinct !DISubprogram(...)` node for a function definition and return its 0-based id."

	| safeLine spFlags |
	safeLine := self normalizeDwarfLine: lineInt.
	spFlags := String streamContents: [ :fs |
		           fs nextPutAll: 'DISPFlagDefinition'.
		           isLocalBool == true ifTrue: [ fs nextPutAll: ' | DISPFlagLocalToUnit' ].
		           isOptBool == true ifTrue: [ fs nextPutAll: ' | DISPFlagOptimized' ] ].
	^ self addMetadataNode: (String streamContents: [ :s |
		   s
			   nextPutAll: 'distinct !DISubprogram(name: "';
			   nextPutAll: (LLVMIRPrinter escapeIRString: nameString);
			   nextPut: $".
		   (linkageNameOrNil notNil and: [ linkageNameOrNil isNotEmpty ]) ifTrue: [
			   s
				   nextPutAll: ', linkageName: "';
				   nextPutAll: (LLVMIRPrinter escapeIRString: linkageNameOrNil);
				   nextPut: $" ].
		   s
			   nextPutAll: ', scope: !';
			   print: fileId;
			   nextPutAll: ', file: !';
			   print: fileId;
			   nextPutAll: ', line: ';
			   print: safeLine;
			   nextPutAll: ', type: !';
			   print: subTypeId;
			   nextPutAll: ', scopeLine: ';
			   print: safeLine;
			   nextPutAll: ', spFlags: ';
			   nextPutAll: spFlags;
			   nextPutAll: ', unit: !';
			   print: cuId;
			   nextPut: $) ])
]

{ #category : 'metadata - dwarf' }
LLVMModule >> addDwarfLocalVariableNamed: varName argIndex: oneBasedArgOrNil scopeId: scopeId fileId: fileId line: lineInt typeId: typeId [
	"Register a `!DILocalVariable(...)` node (with `arg: k` when `oneBasedArgOrNil` > 0, omitted for local variables) and return its 0-based id."

	| safeLine |
	safeLine := self normalizeDwarfLine: lineInt.
	^ self addMetadataNode: (String streamContents: [ :s |
		   s
			   nextPutAll: '!DILocalVariable(name: "';
			   nextPutAll: (LLVMIRPrinter escapeIRString: varName);
			   nextPut: $".
		   (oneBasedArgOrNil notNil and: [ oneBasedArgOrNil > 0 ]) ifTrue: [
			   s
				   nextPutAll: ', arg: ';
				   print: oneBasedArgOrNil ].
		   s
			   nextPutAll: ', scope: !';
			   print: scopeId;
			   nextPutAll: ', file: !';
			   print: fileId;
			   nextPutAll: ', line: ';
			   print: safeLine;
			   nextPutAll: ', type: !';
			   print: typeId;
			   nextPut: $) ])
]

{ #category : 'declarations' }
LLVMModule >> functionTypeOf: aNameString ifAbsent: aBlock [
	"The type of a function that this module defines or declares, or nil when its declaration came as text that says too little."

	functions detect: [ :each | each name = aNameString ] ifFound: [ :each | ^ each functionType ].
	(declaredNames includes: aNameString) ifFalse: [ ^ aBlock value ].
	^ declaredTypes at: aNameString ifAbsent: [ nil ]
]

{ #category : 'declarations' }
LLVMModule >> globalText: aString named: aName [
	"The address of a private constant with the text in UTF-8 and a zero byte. Equal texts of the same name share it, and
	another text gets a number behind the name."

	| uniqueName line number |
	uniqueName := aName.
	number := 1.
	[
	line := '@' , uniqueName , ' = private constant [' , (aString utf8Encoded size + 1) asString , ' x i8] c"'
	        , (LLVMIRPrinter escapeIRString: aString) , '\00"'.
	(globalNames includes: uniqueName) and: [ (globals includes: line) not ] ] whileTrue: [
		number := number + 1.
		uniqueName := aName , '.' , number asString ].
	self addRawGlobalLine: line.
	^ LLVMValue global: uniqueName type: LLVMType ptr
]

{ #category : 'metadata - dwarf' }
LLVMModule >> normalizeDwarfColumn: colIntOrNil [
	"Normalize a 1-based DWARF column number: nil/<= 0 clamps to 1, 1..65535 stays exact, and > 65535 emits DWARF unknown-column sentinel 0 (LLVM LLParser rejects !DILocation column > UINT16_MAX)."

	| c |
	c := (colIntOrNil ifNil: [ 1 ]) max: 1.
	^ c > 65535
		  ifTrue: [ 0 ]
		  ifFalse: [ c ]
]

{ #category : 'metadata - dwarf' }
LLVMModule >> normalizeDwarfLine: lineIntOrNil [
	"Normalize a 1-based DWARF line number: nil/<= 0 clamps to 1, and LLVM refuses more than 32 bits."

	^ ((lineIntOrNil ifNil: [ 1 ]) max: 1) min: 16rFFFFFFFF
]

{ #category : 'metadata - dwarf' }
LLVMModule >> addDwarfLexicalBlockScopeId: parentScopeId fileId: fileId line: lineInt column: colInt [
	"Register a `distinct !DILexicalBlock(...)` node for a nested lexical scope and return its 0-based id."

	| safeLine safeCol |
	safeLine := self normalizeDwarfLine: lineInt.
	safeCol := self normalizeDwarfColumn: colInt.
	^ self addMetadataNode: (String streamContents: [ :s |
		   s
			   nextPutAll: 'distinct !DILexicalBlock(scope: !';
			   print: parentScopeId;
			   nextPutAll: ', file: !';
			   print: fileId;
			   nextPutAll: ', line: ';
			   print: safeLine;
			   nextPutAll: ', column: ';
			   print: safeCol;
			   nextPut: $) ])
]

{ #category : 'metadata - dwarf' }
LLVMModule >> ensureDwarfLocationLine: lineInt column: colInt scopeId: scopeId [
	"Register (deduplicated) a `!DILocation(line: L, column: C, scope: !S)` node (nil/<= 0 clamped to 1, column > 65535 emitted as 0) and return its 0-based id."

	| safeLine safeCol |
	safeLine := self normalizeDwarfLine: lineInt.
	safeCol := self normalizeDwarfColumn: colInt.
	^ self ensureMetadataNode: (String streamContents: [ :s |
		   s
			   nextPutAll: '!DILocation(line: ';
			   print: safeLine;
			   nextPutAll: ', column: ';
			   print: safeCol;
			   nextPutAll: ', scope: !';
			   print: scopeId;
			   nextPut: $) ])
]

{ #category : 'metadata' }
LLVMModule >> enableExternalCFunctions [
	"Opt this module into `!llvmir.orc.extern_c` arbitrary C symbol resolution on primitive units, allocating the `!{i32 1}` operand node dynamically and deduplicating repeated calls."

	| existing nodeId |
	existing := self namedMetadataAssociationAt: 'llvmir.orc.extern_c'.
	(existing notNil and: [ existing value isNotEmpty ]) ifTrue: [
		^ existing value first ].
	nodeId := self addMetadataNode: '!{i32 1}'.
	existing
		ifNil: [
			namedMetadata add:
				'llvmir.orc.extern_c' -> (OrderedCollection with: nodeId) ]
		ifNotNil: [ existing value add: nodeId ].
	^ nodeId
]

{ #category : 'private' }
LLVMModule >> namedMetadataAssociationAt: aNameString [

	^ namedMetadata
		  detect: [ :assoc | assoc key = aNameString ]
		  ifNone: [ nil ]
]

{ #category : 'metadata' }
LLVMModule >> ensureEmptyMetadataId [
	"Lazily register and deduplicate `!{}` for `!noundef`, `!invariant.load`, `!invariant.group`, or `!unpredictable` metadata."

	^ self ensureMetadataNode: '!{}'
]

{ #category : 'metadata' }
LLVMModule >> ensureInvariantGroupId [
	"Return the deduplicated `!{}` metadata id for `!invariant.group`."

	^ self ensureEmptyMetadataId
]

{ #category : 'metadata' }
LLVMModule >> ensureInvariantLoadId [
	"Lazily register and cache `!{}` for `!invariant.load` metadata and return its 0-based id."

	invariantLoadMetadataId ifNotNil: [ ^ invariantLoadMetadataId ].
	invariantLoadMetadataId := self ensureMetadataNode: '!{}'.
	^ invariantLoadMetadataId
]

{ #category : 'metadata' }
LLVMModule >> ensureNoundefId [
	"Return the deduplicated `!{}` metadata id for `!noundef` load metadata."

	^ self ensureEmptyMetadataId
]

{ #category : 'metadata' }
LLVMModule >> ensureLikelyBranchWeightsId [
	"Lazily register and cache `!{!""branch_weights"", i32 2000, i32 1}` and return its 0-based id."

	likelyBranchWeightsId ifNotNil: [ ^ likelyBranchWeightsId ].
	likelyBranchWeightsId := self ensureMetadataNode: '!{!"branch_weights", i32 2000, i32 1}'.
	^ likelyBranchWeightsId
]

{ #category : 'metadata' }
LLVMModule >> ensureMetadataNode: aContentString [
	"Return the 0-based id of an existing metadata node matching `aContentString`, or register a new one."

	| idx |
	idx := context metadataNodes indexOf: aContentString.
	idx > 0 ifTrue: [ ^ idx - 1 ].
	^ self addMetadataNode: aContentString
]

{ #category : 'metadata' }
LLVMModule >> ensureRangeIdLow: lowInt high: highInt bitWidth: bitsInt [
	"Register (deduplicated) a `!{i<bits> <low>, i<bits> <high>}` range metadata node and return its 0-based id."

	(bitsInt isInteger and: [ #( 8 16 32 64 ) includes: bitsInt ]) ifFalse: [
		self error:
			'ensureRangeIdLow:high:bitWidth: expects bitWidth in #(8 16 32 64), got '
			, bitsInt printString ].
	(lowInt isInteger and: [ highInt isInteger and: [ lowInt < highInt ] ]) ifFalse: [
		self error:
			'ensureRangeIdLow:high:bitWidth: expects integers with low < high, got '
			, lowInt printString , ' and ' , highInt printString ].
	^ self ensureMetadataNode: (String streamContents: [ :s |
		   s
			   nextPutAll: '!{i';
			   print: bitsInt;
			   space;
			   print: lowInt;
			   nextPutAll: ', i';
			   print: bitsInt;
			   space;
			   print: highInt;
			   nextPut: $} ])
]

{ #category : 'metadata' }
LLVMModule >> ensureSpur64TbaaTree [
	"Lazily emit the 4-leaf disjoint Spur64 TBAA tree deterministically:
	 - vm_hot_state: fields of LLVMIRHotState accessed through %vm (and VM runtime state pointers)
	 - stack_frame:  StackPage temps/args/eval stack slots accessed through %fp/%sp
	 - spur_header:  8-byte Spur64 object header word at offset 0 (and hidden overflow size at -8)
	 - spur_payload: Spur64 object payload words/bytes/floats at offset >= 8 (unsubdivided for soundness)"

	| vmType sfType hdrType payType |
	tbaaRootId ifNotNil: [ ^ self ].
	tbaaRootId := self ensureMetadataNode: '!{!"Spur64 TBAA"}'.
	vmType := self ensureMetadataNode: '!{!"vm_hot_state", !' , tbaaRootId asString , ', i64 0}'.
	tbaaVmHotStateId := self ensureMetadataNode: '!{!' , vmType asString , ', !' , vmType asString , ', i64 0}'.
	sfType := self ensureMetadataNode: '!{!"stack_frame", !' , tbaaRootId asString , ', i64 0}'.
	tbaaStackFrameId := self ensureMetadataNode: '!{!' , sfType asString , ', !' , sfType asString , ', i64 0}'.
	hdrType := self ensureMetadataNode: '!{!"spur_header", !' , tbaaRootId asString , ', i64 0}'.
	tbaaSpurHeaderId := self ensureMetadataNode: '!{!' , hdrType asString , ', !' , hdrType asString , ', i64 0}'.
	payType := self ensureMetadataNode: '!{!"spur_payload", !' , tbaaRootId asString , ', i64 0}'.
	tbaaSpurPayloadId := self ensureMetadataNode: '!{!' , payType asString , ', !' , payType asString , ', i64 0}'
]

{ #category : 'metadata' }
LLVMModule >> ensureUnlikelyBranchWeightsId [
	"Lazily register and cache `!{!""branch_weights"", i32 1, i32 2000}` and return its 0-based id."

	unlikelyBranchWeightsId ifNotNil: [ ^ unlikelyBranchWeightsId ].
	unlikelyBranchWeightsId := self ensureMetadataNode: '!{!"branch_weights", i32 1, i32 2000}'.
	^ unlikelyBranchWeightsId
]

{ #category : 'metadata' }
LLVMModule >> ensureUnpredictableId [
	"Lazily register and cache `!{}` for `!unpredictable` branch metadata and return its 0-based id."

	unpredictableMetadataId ifNotNil: [ ^ unpredictableMetadataId ].
	unpredictableMetadataId := self ensureMetadataNode: '!{}'.
	^ unpredictableMetadataId
]

{ #category : 'metadata' }
LLVMModule >> hasSpur64TbaaTree [

	^ tbaaRootId notNil
]

{ #category : 'private' }
LLVMModule >> recordTypeOf: aNameString returnType: aReturnType paramTypes: aParamTypesArray isVarArg: aBoolean [
	"A parameter can be a string, which is its type and its attributes."

	| types |
	types := aParamTypesArray collect: [ :each |
		         each isString
			         ifTrue: [
				         { LLVMType ptr. LLVMType i1. LLVMType i8. LLVMType i16. LLVMType i32. LLVMType i64. LLVMType double. LLVMType float }
					         detect: [ :type | type irString = (each substrings: ' ') first ]
					         ifNone: [ ^ self ] ]
			         ifFalse: [ each ] ].
	declaredTypes at: aNameString put: (LLVMType functionReturning: aReturnType params: types isVarArg: aBoolean == true)
]

{ #category : 'metadata' }
LLVMModule >> tbaaRootId [

	self ensureSpur64TbaaTree.
	^ tbaaRootId
]

{ #category : 'metadata' }
LLVMModule >> tbaaSpurHeaderId [

	self ensureSpur64TbaaTree.
	^ tbaaSpurHeaderId
]

{ #category : 'metadata' }
LLVMModule >> tbaaSpurMethodLiteralId [
	"Lazily register the 5th disjoint Spur64 TBAA leaf `spur_method_literal` under `tbaaRootId` (`!""Spur64 TBAA""`) only when requested, preserving deterministic baseline metadata node numbering when unused."

	| rootId litType |
	tbaaSpurMethodLiteralId ifNotNil: [ ^ tbaaSpurMethodLiteralId ].
	rootId := self tbaaRootId.
	litType := self ensureMetadataNode: '!{!"spur_method_literal", !' , rootId asString , ', i64 0}'.
	tbaaSpurMethodLiteralId := self ensureMetadataNode:
		                           '!{!' , litType asString , ', !' , litType asString , ', i64 0}'.
	^ tbaaSpurMethodLiteralId
]

{ #category : 'metadata' }
LLVMModule >> tbaaSpurPayloadId [

	self ensureSpur64TbaaTree.
	^ tbaaSpurPayloadId
]

{ #category : 'metadata' }
LLVMModule >> tbaaStackFrameId [

	self ensureSpur64TbaaTree.
	^ tbaaStackFrameId
]

{ #category : 'metadata' }
LLVMModule >> tbaaVmHotStateId [

	self ensureSpur64TbaaTree.
	^ tbaaVmHotStateId
]

{ #category : 'accessing' }
LLVMModule >> context [

	^ context
]

{ #category : 'declarations' }
LLVMModule >> declareExternalGlobal: aNameString type: anLLVMType align: alignInteger [

	| declLine |
	(globalNames includes: aNameString) ifTrue: [
		^ LLVMValue global: aNameString type: LLVMType ptr ].
	globalNames add: aNameString.
	declLine := String streamContents: [ :s |
		            s
			            nextPut: $@;
			            nextPutAll: (LLVMIRPrinter formatIdentifier: aNameString);
			            nextPutAll: ' = external global ';
			            nextPutAll: anLLVMType irString.
		            alignInteger ifNotNil: [
			            s
				            nextPutAll: ', align ';
				            print: alignInteger ] ].
	globals add: declLine.
	^ LLVMValue global: aNameString type: LLVMType ptr
]

{ #category : 'declarations' }
LLVMModule >> callingConvForDeclaredFunction: aNameString [
	"Return the explicit LLVM calling convention string (e.g. 'preserve_mostcc') recorded for a declared external function, or nil for default ccc."

	| key |
	declaredCallingConvs ifNil: [ ^ nil ].
	aNameString ifNil: [ ^ nil ].
	key := aNameString asString.
	(key beginsWith: '@') ifTrue: [ key := key allButFirst ].
	^ declaredCallingConvs at: key ifAbsent: [ nil ]
]

{ #category : 'declarations' }
LLVMModule >> declareFunction: aNameString callingConv: ccStringOrNil returnType: aReturnType paramTypes: aParamTypesArray attributes: attrStringOrNil [

	^ self
		  declareFunction: aNameString
		  callingConv: ccStringOrNil
		  returnType: aReturnType
		  paramTypes: aParamTypesArray
		  isVarArg: false
		  attributes: attrStringOrNil
]

{ #category : 'declarations' }
LLVMModule >> declareFunction: aNameString callingConv: ccStringOrNil returnType: aReturnType paramTypes: aParamTypesArray isVarArg: isVarArgBool attributes: attrStringOrNil [

	| declLine hasCC |
	((declaredNames includes: aNameString) or: [
		 functions anySatisfy: [ :f | f name = aNameString ] ]) ifTrue: [
		^ LLVMValue global: aNameString type: LLVMType ptr ].
	declaredNames add: aNameString.
	hasCC := ccStringOrNil notNil and: [ ccStringOrNil isNotEmpty ].
	hasCC ifTrue: [
		declaredCallingConvs ifNil: [ declaredCallingConvs := Dictionary new ].
		declaredCallingConvs at: aNameString put: ccStringOrNil ].
	self recordTypeOf: aNameString returnType: aReturnType paramTypes: aParamTypesArray isVarArg: isVarArgBool.
	declLine := String streamContents: [ :s |
		            s nextPutAll: 'declare '.
		            hasCC ifTrue: [
			            s
				            nextPutAll: ccStringOrNil;
				            space ].
		            s
			            nextPutAll: aReturnType irString;
			            nextPutAll: ' @';
			            nextPutAll: (LLVMIRPrinter formatIdentifier: aNameString);
			            nextPut: $(.
		            aParamTypesArray withIndexDo: [ :pt :i |
			            i > 1 ifTrue: [ s nextPutAll: ', ' ].
			            s nextPutAll: (pt isString
					             ifTrue: [ pt ]
					             ifFalse: [ pt irString ]) ].
		            isVarArgBool == true ifTrue: [
			            aParamTypesArray isNotEmpty ifTrue: [ s nextPutAll: ', ' ].
			            s nextPutAll: '...' ].
		            s nextPut: $).
		            (attrStringOrNil notNil and: [ attrStringOrNil isNotEmpty ]) ifTrue: [
			            s
				            space;
				            nextPutAll: attrStringOrNil ] ].
	declarations add: declLine.
	^ LLVMValue global: aNameString type: LLVMType ptr
]

{ #category : 'declarations' }
LLVMModule >> declareVariadicFunction: aNameString returnType: aReturnType paramTypes: paramTypesCollection [

	^ self
		  declareVariadicFunction: aNameString
		  returnType: aReturnType
		  paramTypes: paramTypesCollection
		  attributes: nil
]

{ #category : 'declarations' }
LLVMModule >> declareVariadicFunction: aNameString returnType: aReturnType paramTypes: paramTypesCollection attributes: attrStringOrNil [

	^ self
		  declareFunction: aNameString
		  callingConv: nil
		  returnType: aReturnType
		  paramTypes: paramTypesCollection
		  isVarArg: true
		  attributes: attrStringOrNil
]

{ #category : 'declarations' }
LLVMModule >> declareFunction: aNameString returnType: aReturnType paramTypes: aParamTypesArray [

	^ self
		  declareFunction: aNameString
		  returnType: aReturnType
		  paramTypes: aParamTypesArray
		  attributes: nil
]

{ #category : 'declarations' }
LLVMModule >> declareFunction: aNameString returnType: aReturnType paramTypes: aParamTypesArray attributes: attrStringOrNil [

	^ self
		  declareFunction: aNameString
		  callingConv: nil
		  returnType: aReturnType
		  paramTypes: aParamTypesArray
		  attributes: attrStringOrNil
]

{ #category : 'declarations' }
LLVMModule >> addRawDeclarationLine: aDeclLine named: aNameString callingConv: ccStringOrNil [

	| hasCC |
	((declaredNames includes: aNameString) or: [
		 functions anySatisfy: [ :f | f name = aNameString ] ]) ifTrue: [ ^ self ].
	declaredNames add: aNameString.
	hasCC := ccStringOrNil notNil and: [ ccStringOrNil isNotEmpty ].
	hasCC ifTrue: [
		declaredCallingConvs ifNil: [ declaredCallingConvs := Dictionary new ].
		declaredCallingConvs at: aNameString put: ccStringOrNil ].
	declarations add: aDeclLine
]

{ #category : 'declarations' }
LLVMModule >> addRawGlobalLine: aGlobalDeclLine [
	"Add a printed global of another module. Its name is recorded, so that a later declareExternalGlobal:type:align: does not declare it again."

	| name |
	name := self class symbolNameInLine: aGlobalDeclLine.
	(globalNames includes: name) ifTrue: [ ^ self ].
	globalNames add: name.
	globals add: aGlobalDeclLine
]

{ #category : 'functions' }
LLVMModule >> addImportedFunction: anLLVMFunction [

	(functions anySatisfy: [ :f | f name = anLLVMFunction name ]) ifFalse: [
		functions add: anLLVMFunction ].
	^ anLLVMFunction
]

{ #category : 'accessing' }
LLVMModule >> declarations [

	^ declarations copy
]

{ #category : 'functions' }
LLVMModule >> defineFunction: aNameString returnType: aReturnType paramTypes: aParamTypesArray paramNames: aParamNamesArray [

	^ self
		  defineFunction: aNameString
		  returnType: aReturnType
		  paramTypes: aParamTypesArray
		  paramNames: aParamNamesArray
		  attributes: 'nounwind'
]

{ #category : 'functions' }
LLVMModule >> defineFunction: aNameString returnType: aReturnType paramTypes: aParamTypesArray paramNames: aParamNamesArray attributes: attrStringOrNil [

	| fn |
	fn := LLVMFunction
		      named: aNameString
		      returnType: aReturnType
		      paramTypes: aParamTypesArray
		      paramNames: aParamNamesArray
		      in: self.
	fn attributes: attrStringOrNil.
	functions add: fn.
	^ fn
]

{ #category : 'accessing' }
LLVMModule >> functions [

	^ functions copy
]

{ #category : 'accessing' }
LLVMModule >> globals [

	^ globals copy
]

{ #category : 'initialization' }
LLVMModule >> initialize [

	super initialize.
	name := 'module'.
	context := LLVMContext new.
	declarations := OrderedCollection new.
	declaredNames := Set new.
	declaredCallingConvs := Dictionary new.
	declaredTypes := Dictionary new.
	globals := OrderedCollection new.
	globalNames := Set new.
	functions := OrderedCollection new.
	namedMetadata := OrderedCollection new.
	preserveMostColdHelpers := false
]

{ #category : 'accessing' }
LLVMModule >> metadataNodes [

	^ context metadataNodes
]

{ #category : 'accessing' }
LLVMModule >> name [

	^ name
]

{ #category : 'accessing' }
LLVMModule >> name: aString [

	name := aString
]

{ #category : 'accessing' }
LLVMModule >> namedMetadata [

	^ namedMetadata copy
]

{ #category : 'accessing' }
LLVMModule >> preserveMostColdHelpers [
	"Answer whether the 7 AOT-only cold runtime helpers should be declared and called with preserve_mostcc (fail-closed default: false)."

	^ preserveMostColdHelpers == true
]

{ #category : 'accessing' }
LLVMModule >> preserveMostColdHelpers: aBoolean [

	preserveMostColdHelpers := aBoolean == true
]

{ #category : 'printing' }
LLVMModule >> printIR [

	^ LLVMIRPrinter printModule: self
]

{ #category : 'printing' }
LLVMModule >> printOn: aStream [

	super printOn: aStream.
	aStream
		nextPut: $(;
		nextPutAll: name;
		nextPutAll: ', ';
		print: functions size;
		nextPutAll: ' fn)';
		yourself
]

{ #category : 'accessing' }
LLVMModule >> targetDataLayout [

	^ targetDataLayout
]

{ #category : 'accessing' }
LLVMModule >> targetDataLayout: aStringOrNil [

	targetDataLayout := aStringOrNil
]

{ #category : 'accessing' }
LLVMModule >> targetTriple [

	^ targetTriple
]

{ #category : 'accessing' }
LLVMModule >> targetTriple: aStringOrNil [

	targetTriple := aStringOrNil
]
