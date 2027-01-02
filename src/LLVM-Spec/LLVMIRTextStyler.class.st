"
I am a lightweight, O(N) pure-Smalltalk lexical syntax highlighter for LLVM IR used consistently across all `LLVM-Spec` presenters (`LLVMCompiledMethodIRPresenter`, `LLVMGenericFunction`, and `LLVMOrcPrimitiveOverride`).

My Light and Dark palettes match Pharo's `ModernMorphic` and `TreeSitter-Spec` (`TSHighlightStyler`) GitHub-Light / Tokyo-Night color schemes, adapting automatically to the active UI theme luminance. I build a `RunArray` in a single strictly linear pass (avoiding quadratic `Text>>addAttribute:from:to:` splits) and preserve exact character indices (`(LLVMIRTextStyler style: s) asString = s`) so SistaV1 PC selection intervals stay 100% aligned.
"
Class {
	#name : 'LLVMIRTextStyler',
	#superclass : 'Object',
	#classVars : [
		'AttributeWords',
		'KeywordWords',
		'TypeWords'
	],
	#category : 'LLVM-Spec-UI',
	#package : 'LLVM-Spec',
	#tag : 'UI'
}

{ #category : 'lexical tables' }
LLVMIRTextStyler class >> attributeWords [

	^ AttributeWords ifNil: [
		  AttributeWords := Set withAll: #(
			  'align' 'alwaysinline' 'argmemonly' 'cc' 'ccc' 'cold' 'contract'
			  'dso_local' 'eq' 'exact' 'fast' 'fastcc' 'false' 'immarg' 'inaccessiblememonly'
			  'inbounds' 'internal' 'linkonce_odr' 'local_unnamed_addr' 'memory'
			  'ne' 'noalias' 'nocapture' 'nofree' 'noinline' 'nonnull' 'noundef'
			  'nounwind' 'nsw' 'null' 'nuw' 'oeq' 'oge' 'ogt' 'ole' 'olt' 'one'
			  'ord' 'poison' 'preserve_mostcc' 'preserve_nonecc' 'private'
			  'readnone' 'readonly' 'reassoc' 'sge' 'sgt' 'sle' 'slt' 'true'
			  'ueq' 'uge' 'ugt' 'ule' 'ult' 'undef' 'une' 'unnamed_addr' 'uno'
			  'uwtable' 'willreturn' 'writeonly' 'zeroinitializer' ) ]
]

{ #category : 'palettes' }
LLVMIRTextStyler class >> darkPalette [
	"Tokyo Night / One Dark palette matching TSHighlightStyler darkPalette."

	^ Dictionary new
		  at: #comment put: { Color fromHexString: '7A869A'. #italic };
		  at: #string put: { Color fromHexString: '9ECE6A'. nil };
		  at: #number put: { Color fromHexString: 'FF9E64'. nil };
		  at: #keyword put: { Color fromHexString: 'BB9AF7'. #bold };
		  at: #type put: { Color fromHexString: '2AC3DE'. nil };
		  at: #global put: { Color fromHexString: '7DCFFF'. #bold };
		  at: #local put: { Color fromHexString: 'E0AF68'. nil };
		  at: #label put: { Color fromHexString: '7AA2F7'. #bold };
		  at: #metadata put: { Color fromHexString: '73DACA'. nil };
		  at: #attribute put: { Color fromHexString: 'F7768E'. nil };
		  yourself
]

{ #category : 'palettes' }
LLVMIRTextStyler class >> defaultPalette [

	| isDark |
	isDark := [ Smalltalk ui theme backgroundColor luminance < 0.5 ]
		          on: Error
		          do: [ false ].
	^ isDark
		  ifTrue: [ self darkPalette ]
		  ifFalse: [ self lightPalette ]
]

{ #category : 'lexical tables' }
LLVMIRTextStyler class >> keywordWords [

	^ KeywordWords ifNil: [
		  KeywordWords := Set withAll: #(
			  'add' 'alloca' 'and' 'ashr' 'atomicrmw' 'attributes' 'bitcast' 'br'
			  'call' 'cmpxchg' 'constant' 'datalayout' 'declare' 'default' 'define'
			  'external' 'extractelement' 'extractvalue' 'fadd' 'fcmp' 'fdiv'
			  'fence' 'fmul' 'fneg' 'fpext' 'fptosi' 'fptoui' 'fptrunc' 'freeze'
			  'frem' 'fsub' 'getelementptr' 'global' 'icmp' 'insertelement'
			  'insertvalue' 'inttoptr' 'invoke' 'label' 'load' 'lshr' 'mul'
			  'musttail' 'or' 'phi' 'ptrtoint' 'ret' 'sdiv' 'select' 'sext'
			  'shl' 'shufflevector' 'sitofp' 'srem' 'store' 'sub' 'switch'
			  'tail' 'target' 'to' 'triple' 'trunc' 'type' 'udiv' 'uitofp'
			  'unreachable' 'urem' 'xor' 'zext' ) ]
]

{ #category : 'palettes' }
LLVMIRTextStyler class >> lightPalette [
	"GitHub Light palette matching TSHighlightStyler lightPalette & ModernMorphic Light."

	^ Dictionary new
		  at: #comment put: { Color fromHexString: '6A737D'. #italic };
		  at: #string put: { Color fromHexString: '22863A'. nil };
		  at: #number put: { Color fromHexString: 'D73A49'. nil };
		  at: #keyword put: { Color fromHexString: '6F42C1'. #bold };
		  at: #type put: { Color fromHexString: '005CC5'. nil };
		  at: #global put: { Color fromHexString: '005CC5'. #bold };
		  at: #local put: { Color fromHexString: 'E36209'. nil };
		  at: #label put: { Color fromHexString: '032F62'. #bold };
		  at: #metadata put: { Color fromHexString: '22863A'. nil };
		  at: #attribute put: { Color fromHexString: 'B31D28'. nil };
		  yourself
]

{ #category : 'styling' }
LLVMIRTextStyler class >> markLinesWith: aString in: aText [
	"Give a background to the lines of aText that contain aString."

	| mark start |
	mark := TextBackgroundColor color: ((Color fromHexString: 'F2A600') alpha: 0.2).
	start := 1.
	aText asString linesDo: [ :line |
		(line includesSubstring: aString) ifTrue: [ aText addAttribute: mark from: start to: start + line size - 1 ].
		start := start + line size + 1 ].
	^ aText
]

{ #category : 'presenter factory' }
LLVMIRTextStyler class >> newIRCodePresenterOn: aPresenter [
	"Create a consistent read-only, non-wrapping monospace code presenter for LLVM IR across all LLVM-Spec views."

	^ aPresenter newCode
		  withoutSyntaxHighlight;
		  withLineNumbers;
		  beNotEditable;
		  beNotWrapWord;
		  yourself
]

{ #category : 'styling' }
LLVMIRTextStyler class >> style: aString [

	^ self style: aString palette: self defaultPalette
]

{ #category : 'styling' }
LLVMIRTextStyler class >> style: aString palette: aPalette [

	| src len pos cursor atLineStart kwSet typeSet attrSet attrMap runCounts runValues emit |
	src := (aString ifNil: [ '' ]) asString.
	len := src size.
	len = 0 ifTrue: [ ^ '' asText ].

	kwSet := self keywordWords.
	typeSet := self typeWords.
	attrSet := self attributeWords.
	attrMap := self attributeArraysForPalette: aPalette.
	runCounts := OrderedCollection new: 256.
	runValues := OrderedCollection new: 256.
	cursor := 1.

	emit := [ :kind :startIdx :endIdx |
		| attrs |
		startIdx <= endIdx ifTrue: [
			attrs := attrMap at: kind ifAbsent: [ #(  ) ].
			attrs isNotEmpty ifTrue: [
				startIdx > cursor ifTrue: [
					runCounts addLast: startIdx - cursor.
					runValues addLast: #(  ) ].
				runCounts addLast: endIdx - startIdx + 1.
				runValues addLast: attrs.
				cursor := endIdx + 1 ] ] ].

	pos := 1.
	atLineStart := true.

	[ pos <= len ] whileTrue: [
		| ch |
		ch := src at: pos.
		(ch == Character lf or: [ ch == Character cr ])
			ifTrue: [
				atLineStart := true.
				pos := pos + 1 ]
			ifFalse: [
				(ch == Character space or: [ ch == Character tab ])
					ifTrue: [ pos := pos + 1 ]
					ifFalse: [
						ch == $;
							ifTrue: [
								| start |
								start := pos.
								[ pos <= len and: [
									| c |
									c := src at: pos.
									c ~= Character lf and: [ c ~= Character cr ] ] ]
									whileTrue: [ pos := pos + 1 ].
								emit value: #comment value: start value: pos - 1.
								atLineStart := false ]
							ifFalse: [
								ch == $"
									ifTrue: [
										| start done |
										start := pos.
										pos := pos + 1.
										done := false.
										[ pos <= len and: [ done not ] ] whileTrue: [
											| c |
											c := src at: pos.
											pos := pos + 1.
											c == $\
												ifTrue: [ pos <= len ifTrue: [ pos := pos + 1 ] ]
												ifFalse: [ c == $" ifTrue: [ done := true ] ] ].
										emit value: #string value: start value: pos - 1.
										atLineStart := false ]
									ifFalse: [
										(ch == $@ or: [ ch == $% or: [ ch == $! ] ])
											ifTrue: [
												| start kind |
												start := pos.
												kind := ch == $@
													        ifTrue: [ #global ]
													        ifFalse: [ ch == $% ifTrue: [ #local ] ifFalse: [ #metadata ] ].
												pos := pos + 1.
												(pos <= len and: [ (src at: pos) == $" ])
													ifTrue: [
														| done |
														pos := pos + 1.
														done := false.
														[ pos <= len and: [ done not ] ] whileTrue: [
															| c |
															c := src at: pos.
															pos := pos + 1.
															c == $\
																ifTrue: [ pos <= len ifTrue: [ pos := pos + 1 ] ]
																ifFalse: [ c == $" ifTrue: [ done := true ] ] ] ]
													ifFalse: [
														[ pos <= len and: [ self isIdentChar: (src at: pos) ] ]
															whileTrue: [ pos := pos + 1 ] ].
												emit value: kind value: start value: pos - 1.
												atLineStart := false ]
											ifFalse: [
												(ch isLetter or: [ ch == $_ ])
													ifTrue: [
														| start word |
														start := pos.
														[ pos <= len and: [ self isIdentChar: (src at: pos) ] ]
															whileTrue: [ pos := pos + 1 ].
														(atLineStart and: [ pos <= len and: [ (src at: pos) == $: ] ])
															ifTrue: [
																emit value: #label value: start value: pos.
																pos := pos + 1 ]
															ifFalse: [
																word := src copyFrom: start to: pos - 1.
																(kwSet includes: word)
																	ifTrue: [ emit value: #keyword value: start value: pos - 1 ]
																	ifFalse: [
																		((typeSet includes: word) or: [ self isIntTypeWord: word ])
																			ifTrue: [ emit value: #type value: start value: pos - 1 ]
																			ifFalse: [
																				(attrSet includes: word) ifTrue: [
																					emit value: #attribute value: start value: pos - 1 ] ] ] ].
														atLineStart := false ]
													ifFalse: [
														(ch isDigit or: [
															ch == $- and: [ pos < len and: [ (src at: pos + 1) isDigit ] ] ])
															ifTrue: [
																| start |
																start := pos.
																ch == $- ifTrue: [ pos := pos + 1 ].
																[ pos <= len and: [ self isNumberChar: (src at: pos) prev: (src at: pos - 1) ] ]
																	whileTrue: [ pos := pos + 1 ].
																emit value: #number value: start value: pos - 1.
																atLineStart := false ]
															ifFalse: [
																atLineStart := false.
																pos := pos + 1 ] ] ] ] ] ] ] ].

	cursor <= len ifTrue: [
		runCounts addLast: len - cursor + 1.
		runValues addLast: #(  ) ].
	^ Text
		  string: src
		  runs: (RunArray runs: runCounts asArray values: runValues asArray)
]

{ #category : 'lexical tables' }
LLVMIRTextStyler class >> typeWords [

	^ TypeWords ifNil: [
		  TypeWords := Set withAll: #(
			  'bfloat' 'double' 'float' 'fp128' 'half' 'metadata' 'ptr' 'token' 'void' 'x86_fp80' ) ]
]

{ #category : 'private' }
LLVMIRTextStyler class >> attributeArraysForPalette: aPalette [

	| map |
	map := IdentityDictionary new.
	aPalette keysAndValuesDo: [ :key :spec |
		| attrs color emph |
		attrs := OrderedCollection new: 2.
		color := spec first.
		emph := spec second.
		color ifNotNil: [ attrs add: (TextColor color: color) ].
		emph == #bold ifTrue: [ attrs add: TextEmphasis bold ].
		emph == #italic ifTrue: [ attrs add: TextEmphasis italic ].
		map at: key put: attrs asArray ].
	^ map
]

{ #category : 'private' }
LLVMIRTextStyler class >> isIdentChar: aCharacter [

	^ aCharacter isAlphaNumeric or: [
		  aCharacter == $_ or: [ aCharacter == $. or: [ aCharacter == $- or: [ aCharacter == $$ ] ] ] ]
]

{ #category : 'private' }
LLVMIRTextStyler class >> isIntTypeWord: aString [

	| sz |
	sz := aString size.
	(sz < 2 or: [ (aString at: 1) ~= $i ]) ifTrue: [ ^ false ].
	2 to: sz do: [ :idx |
		(aString at: idx) isDigit ifFalse: [ ^ false ] ].
	^ true
]

{ #category : 'private' }
LLVMIRTextStyler class >> isNumberChar: aCharacter prev: prevCharacter [

	(aCharacter isAlphaNumeric or: [ aCharacter == $. ]) ifTrue: [ ^ true ].
	(aCharacter == $+ or: [ aCharacter == $- ]) ifTrue: [
		^ prevCharacter == $e or: [ prevCharacter == $E ] ].
	^ false
]
