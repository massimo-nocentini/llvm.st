"
I am a light-theme-aware Spec2 Inspector presenter for `LLVMMatrix` providing two focused modes (as well as a combined split view when opened standalone):
- `#grid` (**Matrix Grid** tab): dimensions, element type (`Float32` / `Float64`), Frobenius norm, `MatrixVM` availability, and a capped row/column table (`maxDisplayRows = 32`, `maxDisplayCols = 16`) so inspecting a `512x512` or larger matrix is instantaneous;
- `#ir` (**LLVM Matrix IR** tab): syntax-highlighted `@llvm.matrix.*` LLVM 23 IR preview (`LLVMIRTextStyler`) for that matrix's shape (using a bounded `<= 16x16` register tile when `rows > 16` or `cols > 16`), with one-click **Compile Fused ORC Kernel**, **Copy IR**, and **Refresh** actions.
"
Class {
	#name : 'LLVMMatrixPresenter',
	#superclass : 'SpPresenter',
	#instVars : [
		'matrix',
		'mode',
		'headerLabel',
		'fastMathCheck',
		'compileKernelButton',
		'copyIRButton',
		'refreshButton',
		'summaryTable',
		'gridTable',
		'irText',
		'statusLabel',
		'compiledKernel',
		'closeHookWindow'
	],
	#category : 'LLVM-Spec-UI',
	#package : 'LLVM-Spec',
	#tag : 'UI'
}

{ #category : 'constants' }
LLVMMatrixPresenter class >> maxDisplayCols [

	^ 16
]

{ #category : 'constants' }
LLVMMatrixPresenter class >> maxDisplayRows [

	^ 32
]

{ #category : 'constants' }
LLVMMatrixPresenter class >> maxKernelTileDim [

	^ 16
]

{ #category : 'instance creation' }
LLVMMatrixPresenter class >> onMatrix: anLLVMMatrix [

	^ self new
		  matrix: anLLVMMatrix;
		  yourself
]

{ #category : 'private - layout' }
LLVMMatrixPresenter >> buildGridLayout [

	| toolbar split |
	toolbar := SpBoxLayout newLeftToRight
		           spacing: 6;
		           vAlignCenter;
		           add: headerLabel expand: true;
		           add: refreshButton expand: false;
		           yourself.
	split := SpPanedLayout newTopToBottom
		         positionOfSlider: 28 percent;
		         add: summaryTable;
		         add: gridTable;
		         yourself.
	^ SpBoxLayout newTopToBottom
		  spacing: 6;
		  add: toolbar expand: false;
		  add: split;
		  add: statusLabel expand: false;
		  yourself
]

{ #category : 'private - layout' }
LLVMMatrixPresenter >> buildIRLayout [

	| toolbar |
	toolbar := SpBoxLayout newLeftToRight
		           spacing: 6;
		           vAlignCenter;
		           add: headerLabel expand: true;
		           add: fastMathCheck expand: false;
		           add: compileKernelButton expand: false;
		           add: copyIRButton expand: false;
		           add: refreshButton expand: false;
		           yourself.
	^ SpBoxLayout newTopToBottom
		  spacing: 6;
		  add: toolbar expand: false;
		  add: irText;
		  add: statusLabel expand: false;
		  yourself
]

{ #category : 'private - layout' }
LLVMMatrixPresenter >> buildLayoutForMode [

	mode == #grid ifTrue: [ ^ self buildGridLayout ].
	mode == #ir ifTrue: [ ^ self buildIRLayout ].
	^ self buildSplitLayout
]

{ #category : 'private - ir' }
LLVMMatrixPresenter >> buildPreviewIR [

	| tile fmf note ir |
	matrix ifNil: [ ^ '; No LLVMMatrix selected.' ].
	tile := self kernelTileDimensions.
	fmf := fastMathCheck state == true.
	note := (tile first < matrix rows or: [ tile second < matrix cols ])
		        ifTrue: [
			        '; Tiled @llvm.matrix.* register micro-kernel preview (('
			        , tile first asString , 'x' , tile second asString , ') * ('
			        , tile second asString , 'x' , tile third asString
			        , ') tile for ' , matrix rows asString , 'x' , matrix cols asString
			        , ' ' , self dtypeDisplayName , ' matrix)' , String lf ]
		        ifFalse: [
			        '; Exact @llvm.matrix.* fused GEMM kernel (('
			        , tile first asString , 'x' , tile second asString , ') * ('
			        , tile second asString , 'x' , tile third asString , ') -> ('
			        , tile first asString , 'x' , tile third asString , ') for '
			        , matrix rows asString , 'x' , matrix cols asString , ' '
			        , self dtypeDisplayName , ' matrix)' , String lf ].
	ir := LLVMMatrixCompiler
		      buildFusedMatMulAddIRForSymbol: 'llvm_matrix_preview_' , tile first asString
			      , 'x' , tile second asString , 'x' , tile third asString
		      rows: tile first
		      inner: tile second
		      cols: tile third
		      elemType: matrix elementType
		      transA: false
		      transB: false
		      fastMath: fmf.
	^ note , ir
]

{ #category : 'private - layout' }
LLVMMatrixPresenter >> buildSplitLayout [

	| toolbar leftSplit mainSplit |
	toolbar := SpBoxLayout newLeftToRight
		           spacing: 6;
		           vAlignCenter;
		           add: headerLabel expand: true;
		           add: fastMathCheck expand: false;
		           add: compileKernelButton expand: false;
		           add: copyIRButton expand: false;
		           add: refreshButton expand: false;
		           yourself.
	leftSplit := SpPanedLayout newTopToBottom
		             positionOfSlider: 30 percent;
		             add: summaryTable;
		             add: gridTable;
		             yourself.
	mainSplit := SpPanedLayout newLeftToRight
		             positionOfSlider: 50 percent;
		             add: leftSplit;
		             add: irText;
		             yourself.
	^ SpBoxLayout newTopToBottom
		  spacing: 6;
		  add: toolbar expand: false;
		  add: mainSplit;
		  add: statusLabel expand: false;
		  yourself
]

{ #category : 'actions' }
LLVMMatrixPresenter >> compileFusedOrcKernel [

	| tile kernel |
	matrix ifNil: [ ^ self ].
	self disposeCompiledKernel.
	self ensureWindowCloseHook.
	[
	tile := self kernelTileDimensions.
	kernel := LLVMMatrixCompiler
		          compileFusedMatMulAddRows: tile first
		          inner: tile second
		          cols: tile third
		          elemType: matrix elementType
		          transA: false
		          transB: false
		          fastMath: fastMathCheck state == true.
	compiledKernel := kernel.
	irText text: (LLVMIRTextStyler style: kernel ir).
	statusLabel label: (kernel isInstalled
			 ifTrue: [
				 'Compiled & installed live ORC fused kernel @' , kernel symbolName
				 , ' ((' , tile first asString , 'x' , tile second asString , ') * ('
				 , tile second asString , 'x' , tile third asString , ')).' ]
			 ifFalse: [
				 'Generated fused @llvm.matrix.* IR @' , kernel symbolName
				 , ' (live ORC matrix lowering unavailable on this VM; Smalltalk fallback active).' ]) ]
		on: Error
		do: [ :ex | statusLabel label: 'Compile failed: ' , ex messageText ]
]

{ #category : 'accessing' }
LLVMMatrixPresenter >> compiledKernel [

	^ compiledKernel
]

{ #category : 'actions' }
LLVMMatrixPresenter >> copyIRToClipboard [

	Clipboard clipboardText: (irText text ifNil: [ '' ]) asString
]

{ #category : 'layout' }
LLVMMatrixPresenter >> defaultLayout [

	^ self buildLayoutForMode
]

{ #category : 'lifecycle' }
LLVMMatrixPresenter >> disposeCompiledKernel [

	compiledKernel ifNotNil: [ :old |
		[ old dispose ] on: Error do: [ :ignore | ].
		compiledKernel := nil ]
]

{ #category : 'private' }
LLVMMatrixPresenter >> ensureWindowCloseHook [

	self withWindowDo: [ :win |
		(win notNil and: [
			 closeHookWindow ~~ win and: [ win respondsTo: #whenClosedDo: ] ])
			ifTrue: [
				closeHookWindow := win.
				win whenClosedDo: [ self disposeCompiledKernel ] ] ]
]

{ #category : 'private - formatting' }
LLVMMatrixPresenter >> dtypeDisplayName [

	matrix ifNil: [ ^ '-' ].
	^ matrix isFloat32
		  ifTrue: [ 'Float32' ]
		  ifFalse: [ 'Float64' ]
]

{ #category : 'private - formatting' }
LLVMMatrixPresenter >> formatCellNumber: aNumber [

	| f |
	f := aNumber asFloat.
	f isNaN ifTrue: [ ^ 'NaN' ].
	f isInfinite ifTrue: [
		^ f > 0.0
			  ifTrue: [ 'Inf' ]
			  ifFalse: [ '-Inf' ] ].
	^ f printShowingDecimalPlaces: 4
]

{ #category : 'accessing' }
LLVMMatrixPresenter >> gridTable [

	^ gridTable
]

{ #category : 'accessing' }
LLVMMatrixPresenter >> headerLabel [

	^ headerLabel
]

{ #category : 'initialization' }
LLVMMatrixPresenter >> initializePresenters [

	mode := #split.
	headerLabel := self newLabel label: 'No matrix selected'.
	statusLabel := self newLabel label: ''.

	fastMathCheck := self newCheckBox
		                 label: 'Fast-Math (FMA)';
		                 state: false;
		                 whenChangedDo: [ :state | self updateIRPreview ];
		                 yourself.
	compileKernelButton := self newButton
		                       label: 'Compile Fused ORC Kernel';
		                       action: [ self compileFusedOrcKernel ];
		                       yourself.
	copyIRButton := self newButton
		                label: 'Copy IR';
		                action: [ self copyIRToClipboard ];
		                yourself.
	refreshButton := self newButton
		                 label: 'Refresh';
		                 action: [ self refresh ];
		                 yourself.

	summaryTable := self newTable
		                addColumn: ((SpStringTableColumn
				                  title: 'Property'
				                  evaluated: [ :row | row first ]) width: 150);
		                addColumn: (SpStringTableColumn
				                 title: 'Value'
				                 evaluated: [ :row | row second ]);
		                yourself.

	gridTable := self newTable.
	irText := LLVMIRTextStyler newIRCodePresenterOn: self.
	(self respondsTo: #whenWindowChanged:) ifTrue: [
		self whenWindowChanged: [ :win |
			(win notNil and: [
				 closeHookWindow ~~ win and: [ win respondsTo: #whenClosedDo: ] ])
				ifTrue: [
					closeHookWindow := win.
					win whenClosedDo: [ self disposeCompiledKernel ] ] ] ]
]

{ #category : 'initialization' }
LLVMMatrixPresenter >> initializeWindow: aWindowPresenter [

	super initializeWindow: aWindowPresenter.
	aWindowPresenter
		title: (matrix
				 ifNil: [ 'LLVMMatrix Inspector' ]
				 ifNotNil: [
					 'LLVMMatrix ' , matrix rows asString , 'x' , matrix cols asString
					 , ' (' , self dtypeDisplayName , ')' ]);
		initialExtent: 980 @ 620.
	closeHookWindow := aWindowPresenter.
	aWindowPresenter whenClosedDo: [ self disposeCompiledKernel ]
]

{ #category : 'accessing' }
LLVMMatrixPresenter >> irText [

	^ irText
]

{ #category : 'private - ir' }
LLVMMatrixPresenter >> kernelTileDimensions [

	| cap r k c |
	cap := self class maxKernelTileDim.
	r := matrix rows min: cap.
	k := matrix cols min: cap.
	c := k.
	^ { r. k. c }
]

{ #category : 'accessing' }
LLVMMatrixPresenter >> matrix [

	^ matrix
]

{ #category : 'accessing' }
LLVMMatrixPresenter >> matrix: anLLVMMatrix [

	matrix := anLLVMMatrix.
	self syncFromMatrix
]

{ #category : 'accessing' }
LLVMMatrixPresenter >> mode [

	^ mode
]

{ #category : 'accessing' }
LLVMMatrixPresenter >> mode: aModeSymbol [

	| oldMode |
	oldMode := mode.
	mode := aModeSymbol asSymbol.
	self layout: self buildLayoutForMode.
	(oldMode == #grid and: [ mode ~~ #grid and: [ matrix notNil ] ]) ifTrue: [
		self updateIRPreview ]
]

{ #category : 'refreshing' }
LLVMMatrixPresenter >> refresh [

	self syncFromMatrix
]

{ #category : 'accessing' }
LLVMMatrixPresenter >> statusLabel [

	^ statusLabel
]

{ #category : 'private' }
LLVMMatrixPresenter >> summaryRows [

	^ self
		  summaryRowsWithNormString: (self formatCellNumber: matrix frobeniusNorm)
		  matrixVMAvailable: matrix isMatrixVMAvailable
]

{ #category : 'private' }
LLVMMatrixPresenter >> summaryRowsWithNormString: normString matrixVMAvailable: vmAvail [

	| shownR shownC capText |
	shownR := matrix rows min: self class maxDisplayRows.
	shownC := matrix cols min: self class maxDisplayCols.
	capText := (shownR < matrix rows or: [ shownC < matrix cols ])
		           ifTrue: [
			           'Showing top-left ' , shownR asString , 'x' , shownC asString
			           , ' of ' , matrix rows asString , 'x' , matrix cols asString ]
		           ifFalse: [
			           'Full ' , matrix rows asString , 'x' , matrix cols asString , ' grid' ].
	^ {
		  { 'Dimensions'. matrix rows asString , ' x ' , matrix cols asString , ' (' , matrix size asString , ' elements)' }.
		  { 'Element Type'. self dtypeDisplayName , ' (' , matrix data class name asString , ', column-major)' }.
		  { 'Frobenius Norm'. normString }.
		  { 'MatrixVM Backend'. vmAvail
				  ifTrue: [ 'Available (built-in MatrixVM SIMD primitives)' ]
				  ifFalse: [ 'Pure-Smalltalk IEEE-754 Fallback' ] }.
		  { 'Grid Window'. capText } }
]

{ #category : 'accessing' }
LLVMMatrixPresenter >> summaryTable [

	^ summaryTable
]

{ #category : 'private' }
LLVMMatrixPresenter >> syncFromMatrix [

	| vmAvail vmLabel normStr |
	self ensureWindowCloseHook.
	matrix ifNil: [
		headerLabel label: 'No matrix selected'.
		summaryTable items: #(  ).
		gridTable items: #(  ).
		mode ~~ #grid ifTrue: [
			irText text: (LLVMIRTextStyler style: '; No LLVMMatrix selected.') ].
		^ self ].

	vmAvail := matrix isMatrixVMAvailable.
	vmLabel := vmAvail
		           ifTrue: [ 'MatrixVM: Active' ]
		           ifFalse: [ 'MatrixVM: Fallback' ].
	normStr := self formatCellNumber: matrix frobeniusNorm.
	headerLabel label:
		'LLVMMatrix ' , matrix rows asString , 'x' , matrix cols asString
		, '  |  ' , self dtypeDisplayName
		, '  |  norm=' , normStr
		, '  |  ' , vmLabel.

	mode ~~ #ir ifTrue: [
		summaryTable items: (self
				 summaryRowsWithNormString: normStr
				 matrixVMAvailable: vmAvail).
		self updateGridTable ].
	mode ~~ #grid ifTrue: [ self updateIRPreview ]
]

{ #category : 'private' }
LLVMMatrixPresenter >> updateGridTable [

	| shownR shownC truncatedR truncatedC cols rowsList |
	shownR := matrix rows min: self class maxDisplayRows.
	shownC := matrix cols min: self class maxDisplayCols.
	truncatedR := shownR < matrix rows.
	truncatedC := shownC < matrix cols.

	cols := OrderedCollection new: shownC + 2.
	cols add: ((SpStringTableColumn
			  title: 'Row'
			  evaluated: [ :row | row at: 1 ]) width: 64).
	1 to: shownC do: [ :cIdx |
		cols add: ((SpStringTableColumn
				  title: 'Col ' , cIdx asString
				  evaluated: [ :row | row at: cIdx + 1 ]) width: 78) ].
	truncatedC ifTrue: [
		cols add: ((SpStringTableColumn
				  title: '...'
				  evaluated: [ :row | row at: shownC + 2 ]) width: 54) ].

	rowsList := OrderedCollection new: shownR + 1.
	1 to: shownR do: [ :rIdx |
		| cells |
		cells := Array new: (truncatedC
				          ifTrue: [ shownC + 2 ]
				          ifFalse: [ shownC + 1 ]).
		cells at: 1 put: rIdx asString.
		1 to: shownC do: [ :cIdx |
			cells at: cIdx + 1 put: (self formatCellNumber: (matrix at: rIdx at: cIdx)) ].
		truncatedC ifTrue: [ cells at: shownC + 2 put: '...' ].
		rowsList add: cells ].
	truncatedR ifTrue: [
		| tailRow |
		tailRow := Array
			           new: (truncatedC
					            ifTrue: [ shownC + 2 ]
					            ifFalse: [ shownC + 1 ])
			           withAll: '...'.
		tailRow at: 1 put: '... (' , matrix rows asString , ')'.
		rowsList add: tailRow ].

	gridTable columns: cols asArray.
	gridTable items: rowsList asArray
]

{ #category : 'private' }
LLVMMatrixPresenter >> updateIRPreview [

	| ir |
	matrix ifNil: [ ^ self ].
	ir := [ self buildPreviewIR ]
		      on: Error
		      do: [ :ex | '; Failed to build matrix IR preview: ' , ex messageText ].
	irText text: (LLVMIRTextStyler style: ir)
]

{ #category : 'lifecycle' }
LLVMMatrixPresenter >> windowIsClosing [

	super windowIsClosing.
	self disposeCompiledKernel
]
