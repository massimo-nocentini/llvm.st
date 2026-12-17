"
Shared canonical LLVM IR (`canonical.ll`) parser and CFG/SSA line helpers
reused across Pass 1 (native), Pass 1 (WebAssembly), and Pass 2 (Copy-and-Patch
JIT stencils).
"
Class {
	#name : 'LLVMCanonicalModule',
	#superclass : 'Object',
	#instVars : [
		'functions',
		'profMap',
		'llvmDecls'
	],
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'parsing - instructions' }
LLVMCanonicalModule class >> blockSuccessorsForLines: linesCollection terminatingSet: termSet [
	"Answer { isTerminatedByVmIntrinsicBoolean . successorLabelArray }."

	| last trimmed |
	linesCollection do: [ :raw |
		(self parseCallRetLine: raw) ifNotNil: [ :m |
			(termSet includes: (m at: 3)) ifTrue: [ ^ { true. #(  ) } ] ].
		(self parseCallVoidLine: raw) ifNotNil: [ :m |
			(termSet includes: (m at: 1)) ifTrue: [ ^ { true. #(  ) } ] ] ].
	linesCollection isEmpty ifTrue: [ ^ { false. #(  ) } ].
	last := (self stripCommentFrom: linesCollection last) trimBoth.
	(last beginsWith: 'br label %') ifTrue: [
		| lbl |
		lbl := self extractIdentifierFrom: last startingAt: 'br label %' size + 1.
		lbl isEmpty ifFalse: [ ^ { false. { lbl } } ] ].
	(last beginsWith: 'br i1 ') ifTrue: [
		| labels |
		labels := self extractAllLabelRefsIn: last.
		labels size >= 2 ifTrue: [ ^ { false. { labels first. labels second } } ] ].
	(linesCollection anySatisfy: [ :ln | ln trimLeft beginsWith: 'switch ' ]) ifTrue: [
		trimmed := String streamContents: [ :s |
			           linesCollection do: [ :ln |
				           s
					           nextPutAll: (self stripCommentFrom: ln);
					           lf ] ].
		^ { false. self extractAllLabelRefsIn: trimmed } ].
	^ { false. #(  ) }
]

{ #category : 'parsing - instructions' }
LLVMCanonicalModule class >> cleanIrLine: rawLine prefix: prefixString profMap: aProfDictionary [
	"Strip comments, remap `!prof !N` through aProfDictionary, strip `!llvm.loop`/`!tbaa`/`!dbg`/`!range`/`!alias.scope`/`!noalias` metadata and trailing `#N` attribute refs, and prefix every `%name` SSA identifier/label reference with `prefixString`."

	| line idx n |
	line := (self stripCommentFrom: rawLine) trimRight.
	line := self rewriteMetadataAttachmentsIn: line profMap: aProfDictionary.
	line := self stripTrailingAttrGroupIn: line.
	n := line size.
	idx := 1.
	^ String streamContents: [ :s |
		  [ idx <= n ] whileTrue: [
			  | ch |
			  ch := line at: idx.
			  (ch == $% and: [ idx < n and: [ self isIrIdentChar: (line at: idx + 1) ] ])
				  ifTrue: [
					  | end id |
					  end := idx + 1.
					  [ end <= n and: [ self isIrIdentChar: (line at: end) ] ] whileTrue: [ end := end + 1 ].
					  id := line copyFrom: idx + 1 to: end - 1.
					  s
						  nextPut: $%;
						  nextPutAll: prefixString;
						  nextPutAll: id.
					  idx := end ]
				  ifFalse: [
					  s nextPut: ch.
					  idx := idx + 1 ] ] ]
]

{ #category : 'private' }
LLVMCanonicalModule class >> extractAllLabelRefsIn: aString [
	"Return all `<ident>` occurrences following `label %<ident>` in aString."

	| results pos needle hit |
	results := OrderedCollection new.
	needle := 'label %'.
	pos := 1.
	[
		hit := aString findString: needle startingAt: pos.
		hit > 0 ] whileTrue: [
		| start id |
		start := hit + needle size.
		id := self extractIdentifierFrom: aString startingAt: start.
		id isEmpty ifFalse: [ results add: id ].
		pos := start + (id size max: 1) ].
	^ results asArray
]

{ #category : 'private' }
LLVMCanonicalModule class >> extractIdentifierFrom: aString startingAt: startIndex [

	| i n |
	n := aString size.
	i := startIndex.
	[ i <= n and: [ self isIrIdentChar: (aString at: i) ] ] whileTrue: [ i := i + 1 ].
	^ i > startIndex
		  ifTrue: [ aString copyFrom: startIndex to: i - 1 ]
		  ifFalse: [ '' ]
]

{ #category : 'instance creation' }
LLVMCanonicalModule class >> fromFile: aPathOrFileReference [

	| ref text |
	ref := aPathOrFileReference asFileReference.
	text := ref readStreamEncoded: 'utf8' do: [ :s | s contents ].
	^ self fromString: text
]

{ #category : 'instance creation' }
LLVMCanonicalModule class >> fromString: irText [

	^ self new
		  parseText: irText;
		  yourself
]

{ #category : 'private' }
LLVMCanonicalModule class >> isIrIdentChar: aChar [

	| code |
	code := aChar asciiValue.
	^ (code >= 48 and: [ code <= 57 ])
		  or: [ (code >= 65 and: [ code <= 90 ])
		  or: [ (code >= 97 and: [ code <= 122 ])
		  or: [ aChar == $_ or: [ aChar == $. ] ] ] ]
]

{ #category : 'parsing - instructions' }
LLVMCanonicalModule class >> parseArgs: argString [
	"Parse a comma-separated LLVM call argument list (`i64 noundef %2, i32 noundef 1`) into an Array of value tokens (`#('%2' '1')`)."

	| trimmed |
	trimmed := argString trimBoth.
	trimmed isEmpty ifTrue: [ ^ #(  ) ].
	^ ((trimmed splitOn: $,) collect: [ :part |
		   | toks |
		   toks := part trimBoth substrings.
		   toks isEmpty
			   ifTrue: [ '' ]
			   ifFalse: [ toks last ] ]) asArray
]

{ #category : 'private' }
LLVMCanonicalModule class >> parseBranchWeightsLine: aLine [
	"If aLine is `!<id> = !{!""branch_weights"", [!""expected"", ]i32 <w1>, i32 <w2>}`, answer { '!<id>' . '!0'|'!1' }, else nil."

	| bangEq id rest i32First w1Pos w1 w2Pos w2 u1 u2 |
	(aLine beginsWith: '!') ifFalse: [ ^ nil ].
	(aLine includesSubstring: '!"branch_weights"') ifFalse: [ ^ nil ].
	bangEq := aLine findString: ' = !{' startingAt: 2.
	bangEq = 0 ifTrue: [ ^ nil ].
	id := aLine copyFrom: 2 to: bangEq - 1.
	(id isEmpty or: [ id anySatisfy: [ :c | c isDigit not ] ]) ifTrue: [ ^ nil ].
	rest := aLine copyFrom: bangEq + 5 to: aLine size.
	i32First := rest findString: 'i32 ' startingAt: 1.
	i32First = 0 ifTrue: [ ^ nil ].
	w1Pos := i32First + 4.
	w1 := self parseSignedIntIn: rest startingAt: w1Pos.
	w1 ifNil: [ ^ nil ].
	w2Pos := rest findString: 'i32 ' startingAt: (w1 at: 2).
	w2Pos = 0 ifTrue: [ ^ nil ].
	w2 := self parseSignedIntIn: rest startingAt: w2Pos + 4.
	w2 ifNil: [ ^ nil ].
	((w2 at: 2) <= rest size and: [ (rest at: (w2 at: 2)) == $} ]) ifFalse: [ ^ nil ].
	u1 := (w1 at: 1) bitAnd: 16rFFFFFFFF.
	u2 := (w2 at: 1) bitAnd: 16rFFFFFFFF.
	^ {
		  ('!' , id).
		  (u1 >= u2
			   ifTrue: [ '!0' ]
			   ifFalse: [ '!1' ]) }
]

{ #category : 'parsing - instructions' }
LLVMCanonicalModule class >> parseCallRetLine: rawLine [
	"Match `^\s*(%[a-zA-Z0-9_.]+)\s*=\s*(?:(?:tail|musttail)\s+)?call\s+(?:[a-z]+\s+)*(\S+)\s+@(vm_[a-zA-Z0-9_]+)\(([^)]*)\)`.
	 Answer `{ dst . retTy . intrinsicName . argsStr }` or nil."

	| s eqPos dst rhs atVm lparen rparen headToks retTy vmName argsStr |
	s := (self stripCommentFrom: rawLine) trimBoth.
	(s beginsWith: '%') ifFalse: [ ^ nil ].
	eqPos := s indexOf: $=.
	eqPos = 0 ifTrue: [ ^ nil ].
	dst := (s copyFrom: 1 to: eqPos - 1) trimBoth.
	(dst size > 1 and: [ (dst copyFrom: 2 to: dst size) allSatisfy: [ :c | self isIrIdentChar: c ] ])
		ifFalse: [ ^ nil ].
	rhs := (s copyFrom: eqPos + 1 to: s size) trimLeft.
	((rhs beginsWith: 'tail ') or: [ rhs beginsWith: 'musttail ' ]) ifTrue: [
		rhs := (rhs copyFrom: (rhs indexOf: Character space) + 1 to: rhs size) trimLeft ].
	(rhs beginsWith: 'call ') ifFalse: [ ^ nil ].
	rhs := (rhs copyFrom: 6 to: rhs size) trimLeft.
	atVm := rhs findString: '@vm_' startingAt: 1.
	atVm = 0 ifTrue: [ ^ nil ].
	headToks := (rhs copyFrom: 1 to: atVm - 1) trimBoth substrings.
	headToks isEmpty ifTrue: [ ^ nil ].
	retTy := headToks last.
	lparen := rhs indexOf: $( startingAt: atVm + 1.
	lparen = 0 ifTrue: [ ^ nil ].
	vmName := rhs copyFrom: atVm + 1 to: lparen - 1.
	((vmName beginsWith: 'vm_') and: [ vmName allSatisfy: [ :c | c isAlphaNumeric or: [ c == $_ ] ] ])
		ifFalse: [ ^ nil ].
	rparen := rhs indexOf: $) startingAt: lparen + 1.
	rparen = 0 ifTrue: [ ^ nil ].
	argsStr := rhs copyFrom: lparen + 1 to: rparen - 1.
	^ { dst. retTy. vmName. argsStr }
]

{ #category : 'parsing - instructions' }
LLVMCanonicalModule class >> parseCallVoidLine: rawLine [
	"Match `^\s*(?:(?:tail|musttail)\s+)?call\s+(?:[a-z]+\s+)*void\s+@(vm_[a-zA-Z0-9_]+)\(([^)]*)\)`.
	 Answer `{ intrinsicName . argsStr }` or nil."

	| s atVm headToks lparen rparen vmName argsStr |
	s := (self stripCommentFrom: rawLine) trimBoth.
	((s beginsWith: 'tail ') or: [ s beginsWith: 'musttail ' ]) ifTrue: [
		s := (s copyFrom: (s indexOf: Character space) + 1 to: s size) trimLeft ].
	(s beginsWith: 'call ') ifFalse: [ ^ nil ].
	s := (s copyFrom: 6 to: s size) trimLeft.
	atVm := s findString: '@vm_' startingAt: 1.
	atVm = 0 ifTrue: [ ^ nil ].
	headToks := (s copyFrom: 1 to: atVm - 1) trimBoth substrings.
	(headToks isEmpty or: [ headToks last ~= 'void' ]) ifTrue: [ ^ nil ].
	lparen := s indexOf: $( startingAt: atVm + 1.
	lparen = 0 ifTrue: [ ^ nil ].
	vmName := s copyFrom: atVm + 1 to: lparen - 1.
	((vmName beginsWith: 'vm_') and: [ vmName allSatisfy: [ :c | c isAlphaNumeric or: [ c == $_ ] ] ])
		ifFalse: [ ^ nil ].
	rparen := s indexOf: $) startingAt: lparen + 1.
	rparen = 0 ifTrue: [ ^ nil ].
	argsStr := s copyFrom: lparen + 1 to: rparen - 1.
	^ { vmName. argsStr }
]

{ #category : 'private' }
LLVMCanonicalModule class >> parseDefineFunctionName: aLine [
	"If aLine begins with `define ... @<name>(...) ... {`, answer `<name>`, else nil."

	| atPos lparen fname |
	(aLine beginsWith: 'define ') ifFalse: [ ^ nil ].
	(aLine trimRight endsWith: '{') ifFalse: [ ^ nil ].
	atPos := aLine indexOf: $@.
	atPos = 0 ifTrue: [ ^ nil ].
	lparen := aLine indexOf: $( startingAt: atPos + 1.
	lparen <= (atPos + 1) ifTrue: [ ^ nil ].
	fname := aLine copyFrom: atPos + 1 to: lparen - 1.
	(fname allSatisfy: [ :c | c isAlphaNumeric or: [ c == $_ ] ]) ifFalse: [ ^ nil ].
	^ fname
]

{ #category : 'private' }
LLVMCanonicalModule class >> parseLabelLine: rawLine [
	"If rawLine is `^([a-zA-Z0-9_.]+):(?:\s*;.*)?$`, answer label string, else nil."

	| noComment trimmed colonPos lbl |
	rawLine isEmpty ifTrue: [ ^ nil ].
	rawLine first isSeparator ifTrue: [ ^ nil ].
	noComment := self stripCommentFrom: rawLine.
	trimmed := noComment trimRight.
	trimmed isEmpty ifTrue: [ ^ nil ].
	trimmed last == $: ifFalse: [ ^ nil ].
	colonPos := trimmed size.
	colonPos <= 1 ifTrue: [ ^ nil ].
	lbl := trimmed copyFrom: 1 to: colonPos - 1.
	(lbl allSatisfy: [ :c | self isIrIdentChar: c ]) ifFalse: [ ^ nil ].
	^ lbl
]

{ #category : 'private' }
LLVMCanonicalModule class >> parseLlvmDeclareLine: aLine [
	"If aLine matches `^(declare\s+.*@llvm\.[a-zA-Z0-9_.]+\([^)]*\))`, answer that declaration prefix, else nil."

	| atPos rparen |
	(aLine beginsWith: 'declare ') ifFalse: [ ^ nil ].
	atPos := aLine findString: '@llvm.' startingAt: 9.
	atPos = 0 ifTrue: [ ^ nil ].
	rparen := aLine indexOf: $) startingAt: atPos + 6.
	rparen = 0 ifTrue: [ ^ nil ].
	^ aLine copyFrom: 1 to: rparen
]

{ #category : 'private' }
LLVMCanonicalModule class >> parseSignedIntIn: aString startingAt: startIdx [
	"Parse optional `-` + digits at startIdx (skipping leading spaces). Answer `{ intValue . nextIdx }` or nil."

	| i n neg digitsStart val |
	n := aString size.
	i := startIdx.
	[ i <= n and: [ (aString at: i) isSeparator ] ] whileTrue: [ i := i + 1 ].
	i > n ifTrue: [ ^ nil ].
	neg := false.
	(aString at: i) == $- ifTrue: [
		neg := true.
		i := i + 1 ].
	digitsStart := i.
	val := 0.
	[ i <= n and: [ (aString at: i) isDigit ] ] whileTrue: [
		val := val * 10 + ((aString at: i) asciiValue - 48).
		i := i + 1 ].
	i = digitsStart ifTrue: [ ^ nil ].
	^ {
		  (neg
			   ifTrue: [ val negated ]
			   ifFalse: [ val ]).
		  i }
]

{ #category : 'private' }
LLVMCanonicalModule class >> rewriteMetadataAttachmentsIn: aLine profMap: aProfDictionary [
	"Remap `, !prof !N` through aProfDictionary and strip `, !(llvm.loop|tbaa|dbg|range|alias.scope|noalias) !N`."

	| dropped tags out pos n |
	tags := #( 'llvm.loop' 'tbaa' 'dbg' 'range' 'alias.scope' 'noalias' ).
	out := String new writeStream.
	pos := 1.
	n := aLine size.
	[ pos <= n ] whileTrue: [
		| commaBang |
		commaBang := aLine indexOf: $, startingAt: pos.
		commaBang = 0
			ifTrue: [
				out nextPutAll: (aLine copyFrom: pos to: n).
				pos := n + 1 ]
			ifFalse: [
				| k tagEnd tagName idStart idEnd matched |
				out nextPutAll: (aLine copyFrom: pos to: commaBang - 1).
				k := commaBang + 1.
				[ k <= n and: [ (aLine at: k) isSeparator ] ] whileTrue: [ k := k + 1 ].
				matched := false.
				(k <= n and: [ (aLine at: k) == $! ]) ifTrue: [
					tagEnd := k + 1.
					[ tagEnd <= n and: [ self isIrIdentChar: (aLine at: tagEnd) ] ] whileTrue: [
						tagEnd := tagEnd + 1 ].
					tagName := aLine copyFrom: k + 1 to: tagEnd - 1.
					idStart := tagEnd.
					[ idStart <= n and: [ (aLine at: idStart) isSeparator ] ] whileTrue: [
						idStart := idStart + 1 ].
					(idStart < n and: [ (aLine at: idStart) == $! and: [ (aLine at: idStart + 1) isDigit ] ])
						ifTrue: [
							idEnd := idStart + 1.
							[ idEnd <= n and: [ (aLine at: idEnd) isDigit ] ] whileTrue: [ idEnd := idEnd + 1 ].
							tagName = 'prof' ifTrue: [
								| oldId mapped |
								oldId := aLine copyFrom: idStart to: idEnd - 1.
								mapped := aProfDictionary at: oldId ifAbsent: [ '!0' ].
								out
									nextPutAll: ', !prof ';
									nextPutAll: mapped.
								pos := idEnd.
								matched := true ].
							(matched not and: [ tags includes: tagName ]) ifTrue: [
								pos := idEnd.
								matched := true ] ] ].
				matched ifFalse: [
					out nextPut: $,.
					pos := commaBang + 1 ] ] ].
	dropped := out contents.
	^ dropped
]

{ #category : 'parsing - instructions' }
LLVMCanonicalModule class >> simulateBlockTosForLines: linesCollection inHasTos: inHasTosBoolean terminatingSet: termSet [
	"Simulate TOS register occupancy (`true`/`false`) across a canonical block's `@vm_stack_*` intrinsics."

	| hasTos |
	hasTos := inHasTosBoolean.
	linesCollection do: [ :raw |
		(self parseCallRetLine: raw)
			ifNotNil: [ :m |
				| name |
				name := m at: 3.
				(termSet includes: name) ifTrue: [ ^ hasTos ].
				name = 'vm_stack_pop' ifTrue: [ hasTos := false ] ]
			ifNil: [
				(self parseCallVoidLine: raw) ifNotNil: [ :m |
					| name |
					name := m at: 1.
					((name = 'vm_stack_push') or: [ name = 'vm_stack_replace_top' ]) ifTrue: [
						hasTos := true ].
					(#( 'vm_stack_drop' 'vm_stack_drop_dyn' 'vm_stack_flush' ) includes: name)
						ifTrue: [ hasTos := false ] ] ] ].
	^ hasTos
]

{ #category : 'private' }
LLVMCanonicalModule class >> stripCommentFrom: rawLine [

	| semi |
	semi := rawLine indexOf: $;.
	^ semi > 0
		  ifTrue: [ rawLine copyFrom: 1 to: semi - 1 ]
		  ifFalse: [ rawLine ]
]

{ #category : 'private' }
LLVMCanonicalModule class >> stripTrailingAttrGroupIn: aLine [
	"Strip trailing `\s+#\d+\s*$` attribute group reference from call instructions."

	| end digitsStart hashIdx |
	end := aLine size.
	[ end >= 1 and: [ (aLine at: end) isSeparator ] ] whileTrue: [ end := end - 1 ].
	end < 2 ifTrue: [ ^ aLine ].
	digitsStart := end.
	[ digitsStart >= 1 and: [ (aLine at: digitsStart) isDigit ] ] whileTrue: [
		digitsStart := digitsStart - 1 ].
	digitsStart = end ifTrue: [ ^ aLine ].
	(digitsStart >= 2 and: [
		 (aLine at: digitsStart) == $# and: [ (aLine at: digitsStart - 1) isSeparator ] ])
		ifFalse: [ ^ aLine ].
	hashIdx := digitsStart - 1.
	[ hashIdx >= 1 and: [ (aLine at: hashIdx) isSeparator ] ] whileTrue: [
		hashIdx := hashIdx - 1 ].
	^ aLine copyFrom: 1 to: hashIdx
]

{ #category : 'accessing' }
LLVMCanonicalModule >> functionNamed: aName [

	^ functions at: aName
]

{ #category : 'accessing' }
LLVMCanonicalModule >> functionNamed: aName ifAbsent: aBlock [

	^ functions at: aName ifAbsent: aBlock
]

{ #category : 'accessing' }
LLVMCanonicalModule >> functions [

	^ functions
]

{ #category : 'initialization' }
LLVMCanonicalModule >> initialize [

	super initialize.
	functions := Dictionary new.
	profMap := Dictionary new.
	llvmDecls := OrderedCollection new
]

{ #category : 'accessing' }
LLVMCanonicalModule >> llvmDecls [

	^ llvmDecls
]

{ #category : 'parsing' }
LLVMCanonicalModule >> parseText: irText [

	| lines seenDecls i n |
	lines := irText lines.
	functions := Dictionary new.
	profMap := Dictionary new.
	llvmDecls := OrderedCollection new.
	seenDecls := Set new.
	i := 1.
	n := lines size.
	[ i <= n ] whileTrue: [
		| ln bw decl fname |
		ln := lines at: i.
		bw := self class parseBranchWeightsLine: ln.
		bw
			ifNotNil: [
				profMap at: (bw at: 1) put: (bw at: 2).
				i := i + 1 ]
			ifNil: [
				decl := self class parseLlvmDeclareLine: ln.
				decl
					ifNotNil: [
						(seenDecls includes: decl) ifFalse: [
							seenDecls add: decl.
							llvmDecls add: decl ].
						i := i + 1 ]
					ifNil: [
						fname := self class parseDefineFunctionName: ln.
						fname
							ifNotNil: [
								| blocks cur |
								i := i + 1.
								blocks := OrderedCollection new.
								cur := LLVMCanonicalBlock label: '0'.
								[ i <= n and: [ (lines at: i) trimBoth ~= '}' ] ] whileTrue: [
									| raw s lbl |
									raw := lines at: i.
									s := raw trimBoth.
									(s isEmpty or: [ s beginsWith: ';' ]) ifFalse: [
										lbl := self class parseLabelLine: raw.
										lbl
											ifNotNil: [
												(cur lines isNotEmpty or: [ blocks isNotEmpty ]) ifTrue: [
													blocks add: cur ].
												cur := LLVMCanonicalBlock label: lbl ]
											ifNil: [ cur addLine: raw ] ].
									i := i + 1 ].
								blocks add: cur.
								functions at: fname put: (LLVMCanonicalFunction name: fname blocks: blocks).
								i := i + 1 ]
							ifNil: [ i := i + 1 ] ] ] ]
]

{ #category : 'accessing' }
LLVMCanonicalModule >> profMap [

	^ profMap
]
