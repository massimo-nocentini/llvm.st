"
Pure-Smalltalk build-time LLVM IR, Copy-and-Patch JIT stencil header, Pass 3
Offline Whole-Method AOT, and Stage 3 SIMD primitive invariant verifier,
porting the former Python tool `verify_ir.py` with zero external runtime or Python
dependencies.

Supports all 5 verification modes (`pass1-native`, `pass1-wasm`,
`pass2-stencils`, `pass3-aot`, `simd-prims`), built-in positive & negative
invariant self-tests (`runSelfTest`), and in-memory real-artifact mutation
testing (`runMutateRealForMode:options:`).
"
Class {
	#name : 'LLVMIRVerifier',
	#superclass : 'Object',
	#instVars : [
		'datalayout',
		'triple',
		'attrGroups',
		'attrGroupLines',
		'decls',
		'declOrder',
		'funcs',
		'funcOrder',
		'globalsRaw',
		'moduleAsmLines',
		'nounwindInstLines'
	],
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'shared checks' }
LLVMIRVerifier class >> checkDatalayoutAndTripleOn: mod expectedSubstrings: expectedSubs canonicalPath: canonicalPathOrNil errors: errors [

	self
		checkDatalayoutAndTripleOn: mod
		expectedSubstrings: expectedSubs
		canonicalPath: canonicalPathOrNil
		matchOnlyIfTripleMatches: false
		errors: errors
]

{ #category : 'shared checks' }
LLVMIRVerifier class >> checkDatalayoutAndTripleOn: mod expectedSubstrings: expectedSubs canonicalPath: canonicalPathOrNil matchOnlyIfTripleMatches: matchIfSameFamily errors: errors [

	| lowerTriple canPair canDl canTr |
	(mod datalayout isNil or: [ mod datalayout isEmpty ]) ifTrue: [
		errors add: 'Missing `target datalayout` declaration' ].
	(mod triple isNil or: [ mod triple isEmpty ])
		ifTrue: [ errors add: 'Missing `target triple` declaration' ]
		ifFalse: [
			lowerTriple := mod triple asLowercase.
			(expectedSubs anySatisfy: [ :sub | lowerTriple includesSubstring: sub ])
				ifFalse: [
					errors add:
						'Unexpected target triple ''' , mod triple
						, ''' (expected one of ' , expectedSubs printString , ')' ] ].

	(canonicalPathOrNil isNil or: [ canonicalPathOrNil isEmpty ]) ifTrue: [ ^ self ].
	canPair := self parseCanonicalHeaderFile: canonicalPathOrNil.
	canDl := canPair first.
	canTr := canPair second.
	(canDl isNil or: [ canDl isEmpty ])
		ifTrue: [
			errors add:
				'Canonical IR ''' , canonicalPathOrNil
				, ''' is missing `target datalayout`' ]
		ifFalse: [
			(mod datalayout notNil and: [ mod datalayout isNotEmpty ]) ifTrue: [
				(matchIfSameFamily and: [
					 canTr notNil and: [ mod triple notNil ] ])
					ifTrue: [
						| lcCan lcMod sameFamily |
						lcCan := canTr asLowercase.
						lcMod := mod triple asLowercase.
						sameFamily := #( 'wasm64' 'x86_64' 'aarch64' 'arm64' )
							              anySatisfy: [ :fam |
								              (lcCan includesSubstring: fam) and: [
									              lcMod includesSubstring: fam ] ].
						(sameFamily and: [ mod datalayout ~= canDl ]) ifTrue: [
							errors add:
								'Datalayout drift vs canonical.ll:' , String lf
								, '  actual:    ' , mod datalayout , String lf
								, '  canonical: ' , canDl ] ]
					ifFalse: [
						mod datalayout ~= canDl ifTrue: [
							errors add:
								'Datalayout mismatch vs canonical.ll:' , String lf
								, '  actual:    ' , mod datalayout , String lf
								, '  canonical: ' , canDl ] ] ] ]
]

{ #category : 'shared checks' }
LLVMIRVerifier class >> checkHeartbeatFunction: fn expectPresent: expectPresent errors: errors validLoadBlocks: validLoadBlocks [
	"Verify @ioHeartbeatPollCountdown accesses in one IR function. Answer { refCount . loadCount }."

	| hasAny allInsns matchedStoreLines loadLines refSites loadSites |
	hasAny := false.
	(fn at: #blockOrder) do: [ :blk |
		hasAny ifFalse: [
			((fn at: #blocks) at: blk) do: [ :pair |
				((pair second) includesSubstring: '@ioHeartbeatPollCountdown')
					ifTrue: [ hasAny := true ] ] ] ].
	hasAny ifFalse: [ ^ #( 0 0 ) ].

	allInsns := OrderedCollection new.
	(fn at: #blockOrder) do: [ :blk |
		((fn at: #blocks) at: blk) do: [ :pair |
			allInsns add: { blk. pair first. pair second } ] ].
	matchedStoreLines := Set new.
	loadLines := Set new.
	refSites := 0.
	loadSites := 0.

	1 to: allInsns size do: [ :idx |
		| triple blk lineno ins loadVar |
		triple := allInsns at: idx.
		blk := triple first.
		lineno := triple second.
		ins := triple third.
		(ins includesSubstring: '@ioHeartbeatPollCountdown') ifTrue: [
			refSites := refSites + 1 ].
		loadVar := self matchHeartbeatLoadIn: ins.
		loadVar ifNotNil: [
			loadSites := loadSites + 1.
			loadLines add: lineno.
			self
				verifyHeartbeatLoadVar: loadVar
				atIndex: idx
				lineNo: lineno
				block: blk
				inInsns: allInsns
				fnName: (fn at: #name)
				matchedStoreLines: matchedStoreLines
				validLoadBlocks: validLoadBlocks
				errors: errors ] ].

	expectPresent ifTrue: [
		allInsns do: [ :triple |
			| lineno ins |
			lineno := triple second.
			ins := triple third.
			((ins includesSubstring: '@ioHeartbeatPollCountdown') and: [
				 (loadLines includes: lineno) not and: [
					 (matchedStoreLines includes: lineno) not ] ]) ifTrue: [
				errors add:
					'L' , lineno printString , ' (@' , (fn at: #name)
					, '): unclassified @ioHeartbeatPollCountdown access (expected load or matching decrement store): '
					, ins ] ] ].

	^ { refSites. loadSites }
]

{ #category : 'shared checks' }
LLVMIRVerifier class >> checkHeartbeatIrOn: mod expectPresent: expectPresent errors: errors stats: stats [
	"Verify @ioHeartbeatPollCountdown invariants and return Set of block names containing valid loads."

	| refSites loadSites validLoadBlocks |
	refSites := 0.
	loadSites := 0.
	validLoadBlocks := Set new.
	mod funcOrder do: [ :fname |
		| fn counts |
		fn := mod funcs at: fname.
		counts := self
			          checkHeartbeatFunction: fn
			          expectPresent: expectPresent
			          errors: errors
			          validLoadBlocks: validLoadBlocks.
		refSites := refSites + counts first.
		loadSites := loadSites + counts second ].

	stats
		at: 'heartbeat_refs' put: refSites;
		at: 'heartbeat_loads' put: loadSites.
	expectPresent
		ifTrue: [
			loadSites = 0 ifTrue: [
				errors add:
					'Expected >= 1 @ioHeartbeatPollCountdown decrement site in Wasm IR, found 0' ] ]
		ifFalse: [
			refSites > 0 ifTrue: [
				errors add:
					'Expected 0 @ioHeartbeatPollCountdown references in native IR, found '
					, refSites printString ] ].
	^ validLoadBlocks
]

{ #category : 'shared checks' }
LLVMIRVerifier class >> checkNoNoreturnOnRuntimeOn: mod errors: errors [

	mod declOrder do: [ :name |
		| decl |
		decl := mod decls at: name.
		((name beginsWith: 'llvmir_rt_') or: [
			 name = 'llvmir_trampoline_run' ]) ifTrue: [
			((mod
				  effectiveAttrsFor: (decl at: #attrs)
				  groups: (decl at: #attrGroups)) includes: 'noreturn') ifTrue: [
				errors add:
					'L' , (decl at: #lineNo) printString
					, ': forbidden `noreturn` on @' , name ] ] ].
	mod funcOrder do: [ :name |
		| fn |
		fn := mod funcs at: name.
		(name = 'llvmir_trampoline_run' or: [
			 (name beginsWith: 'llvmir_thunk_') or: [
				 name beginsWith: 'llvmir_jit_thunk_' ] ]) ifTrue: [
			((mod
				  effectiveAttrsFor: (fn at: #attrs)
				  groups: (fn at: #attrGroups)) includes: 'noreturn') ifTrue: [
				errors add:
					'L' , (fn at: #lineNo) printString
					, ': forbidden `noreturn` on @' , name ] ] ]
]

{ #category : 'shared checks' }
LLVMIRVerifier class >> checkZeroNounwindOn: mod errors: errors [

	mod attrGroups keys sorted do: [ :gid |
		| toks |
		toks := mod attrGroups at: gid.
		(toks includes: 'nounwind') ifTrue: [
			| lineInfo |
			lineInfo := mod attrGroupLines at: gid.
			errors add:
				'L' , lineInfo first printString
				, ': forbidden `nounwind` in attribute group #' , gid printString
				, ' (Emscripten SJLJ safety)' ] ].
	mod declOrder do: [ :name |
		| decl |
		decl := mod decls at: name.
		((mod
			  effectiveAttrsFor: (decl at: #attrs)
			  groups: (decl at: #attrGroups)) includes: 'nounwind') ifTrue: [
			errors add:
				'L' , (decl at: #lineNo) printString
				, ': forbidden `nounwind` on declaration @' , name ] ].
	mod funcOrder do: [ :name |
		| fn |
		fn := mod funcs at: name.
		((mod
			  effectiveAttrsFor: (fn at: #attrs)
			  groups: (fn at: #attrGroups)) includes: 'nounwind') ifTrue: [
			errors add:
				'L' , (fn at: #lineNo) printString
				, ': forbidden `nounwind` on function @' , name ] ].
	mod nounwindInstLines do: [ :pair |
		errors add:
			'L' , pair first printString
			, ': forbidden `nounwind` attribute in IR instruction: '
			, pair second ]
]

{ #category : 'scanning' }
LLVMIRVerifier class >> containsIrToken: token in: text [

	| pos step n hit endIdx |
	token isEmpty ifTrue: [ ^ false ].
	(text includesSubstring: token) ifFalse: [ ^ false ].
	n := text size.
	step := token size.
	pos := 1.
	[
		hit := text findString: token startingAt: pos.
		hit > 0 ] whileTrue: [
		endIdx := hit + step - 1.
		((hit = 1 or: [ (self isIrIdentChar: (text at: hit - 1)) not ])
			 and: [
				 endIdx = n or: [ (self isIrIdentChar: (text at: endIdx + 1)) not ] ])
			ifTrue: [ ^ true ].
		pos := hit + 1 ].
	^ false
]

{ #category : 'scanning' }
LLVMIRVerifier class >> containsWord: word in: text [

	| pos step n hit endIdx |
	word isEmpty ifTrue: [ ^ false ].
	(text includesSubstring: word) ifFalse: [ ^ false ].
	n := text size.
	step := word size.
	pos := 1.
	[
		hit := text findString: word startingAt: pos.
		hit > 0 ] whileTrue: [
		endIdx := hit + step - 1.
		((hit = 1 or: [ (self isWordChar: (text at: hit - 1)) not ])
			 and: [
				 endIdx = n or: [ (self isWordChar: (text at: endIdx + 1)) not ] ])
			ifTrue: [ ^ true ].
		pos := hit + 1 ].
	^ false
]

{ #category : 'scanning' }
LLVMIRVerifier class >> countChar: targetChar in: aString [

	| count |
	count := 0.
	1 to: aString size do: [ :i |
		(aString at: i) == targetChar ifTrue: [ count := count + 1 ] ].
	^ count
]

{ #category : 'parsing' }
LLVMIRVerifier class >> ensureModule: irTextOrModule [

	^ (irTextOrModule isKindOf: self)
		  ifTrue: [ irTextOrModule ]
		  ifFalse: [ self parseIrText: irTextOrModule ]
]

{ #category : 'scanning' }
LLVMIRVerifier class >> extractAttrGroupRefsFrom: text [
	"Match `(?<!\w)#(\d+)\b` and answer an Array of Integer group IDs."

	| refs i n |
	(text includes: $#) ifFalse: [ ^ #(  ) ].
	refs := OrderedCollection new.
	n := text size.
	i := 1.
	[ i <= n ] whileTrue: [
		((text at: i) == $# and: [
			 (i = 1 or: [ (self isWordChar: (text at: i - 1)) not ]) and: [
				 i < n and: [ (text at: i + 1) isDigit ] ] ])
			ifTrue: [
				| j |
				j := i + 1.
				[ j <= n and: [ (text at: j) isDigit ] ] whileTrue: [ j := j + 1 ].
				(j > n or: [ (self isWordChar: (text at: j)) not ]) ifTrue: [
					refs add: (text copyFrom: i + 1 to: j - 1) asInteger ].
				i := j ]
			ifFalse: [ i := i + 1 ] ].
	^ refs asArray
]

{ #category : 'scanning' }
LLVMIRVerifier class >> extractCcFromHeader: headerLine [

	| atIdx prefix |
	atIdx := headerLine indexOf: $@.
	prefix := atIdx > 0
		          ifTrue: [ headerLine copyFrom: 1 to: atIdx - 1 ]
		          ifFalse: [ headerLine ].
	^ self extractCcFromPrefix: prefix
]

{ #category : 'scanning' }
LLVMIRVerifier class >> extractCcFromPrefix: prefix [

	| pos n hit |
	#( 'preserve_nonecc' 'ghccc' 'fastcc' 'ccc' 'coldcc' 'tailcc' 'swiftcc' )
		do: [ :cc |
			(self containsWord: cc in: prefix) ifTrue: [ ^ cc ] ].
	(prefix includesSubstring: 'cc') ifTrue: [
		n := prefix size.
		pos := 1.
		[
			hit := prefix findString: 'cc' startingAt: pos.
			hit > 0 ] whileTrue: [
			| p |
			p := hit + 2.
			((hit = 1 or: [ (self isWordChar: (prefix at: hit - 1)) not ])
				 and: [ p <= n and: [ (prefix at: p) isSeparator ] ])
				ifTrue: [
					| dStart |
					[ p <= n and: [ (prefix at: p) isSeparator ] ] whileTrue: [
						p := p + 1 ].
					dStart := p.
					[ p <= n and: [ (prefix at: p) isDigit ] ] whileTrue: [
						p := p + 1 ].
					(p > dStart and: [
						 p > n or: [ (self isWordChar: (prefix at: p)) not ] ])
						ifTrue: [
							| numStr |
							numStr := prefix copyFrom: dStart to: p - 1.
							^ numStr = '10'
								  ifTrue: [ 'ghccc' ]
								  ifFalse: [ 'cc ' , numStr ] ] ].
			pos := hit + 1 ] ].
	^ 'ccc'
]

{ #category : 'scanning' }
LLVMIRVerifier class >> extractInlineAttrsAndGroupsFrom: headerLine [
	"Answer `{ tokenSet . groupIdArray }` from the suffix after the parameter list closing `)`."

	| atIdx lparen rparen depth i n inQuote tail tailNoStr |
	atIdx := headerLine indexOf: $@.
	lparen := atIdx > 0
		          ifTrue: [ headerLine indexOf: $( startingAt: atIdx + 1 ]
		          ifFalse: [ headerLine indexOf: $( ].
	rparen := 0.
	lparen > 0 ifTrue: [
		depth := 1.
		inQuote := false.
		n := headerLine size.
		i := lparen + 1.
		[ i <= n and: [ rparen = 0 ] ] whileTrue: [
			| ch |
			ch := headerLine at: i.
			inQuote
				ifTrue: [
					ch == $" ifTrue: [ inQuote := false ].
					(ch == $\ and: [ i < n ]) ifTrue: [ i := i + 1 ] ]
				ifFalse: [
					ch == $"
						ifTrue: [ inQuote := true ]
						ifFalse: [
							ch == $( ifTrue: [ depth := depth + 1 ].
							ch == $) ifTrue: [
								depth := depth - 1.
								depth = 0 ifTrue: [ rparen := i ] ] ] ].
			i := i + 1 ] ].
	rparen = 0 ifTrue: [ rparen := headerLine lastIndexOf: $) ].
	tail := rparen > 0
		        ifTrue: [ headerLine copyFrom: rparen + 1 to: headerLine size ]
		        ifFalse: [ headerLine ].
	tailNoStr := self stripQuotedStrings: tail.
	^ {
		  (self extractWordTokensFrom: tailNoStr).
		  (self extractAttrGroupRefsFrom: tailNoStr) }
]

{ #category : 'scanning' }
LLVMIRVerifier class >> extractIrIdentFrom: aString startingAt: startIdx [
	"Answer `{ identString . nextIdx }` for `[A-Za-z0-9_.$]+` at startIdx, or nil."

	| i n |
	n := aString size.
	i := startIdx.
	[ i <= n and: [ self isIrIdentChar: (aString at: i) ] ] whileTrue: [
		i := i + 1 ].
	^ i > startIdx
		  ifTrue: [ { (aString copyFrom: startIdx to: i - 1). i } ]
		  ifFalse: [ nil ]
]

{ #category : 'scanning' }
LLVMIRVerifier class >> extractIrVarFrom: aString startingAt: startIdx [
	"Answer `{ '%var' . nextIdx }` for `%[A-Za-z0-9_.$]+` at startIdx, or nil."

	| pair |
	(startIdx < aString size and: [ (aString at: startIdx) == $% ])
		ifFalse: [ ^ nil ].
	pair := self extractIrIdentFrom: aString startingAt: startIdx + 1.
	^ pair ifNotNil: [ { ('%' , pair first). pair second } ]
]

{ #category : 'scanning' }
LLVMIRVerifier class >> extractWordTokensFrom: text [
	"Match `\b[a-zA-Z_][a-zA-Z0-9_]*\b` into a Set of Strings."

	| tokens i n |
	tokens := Set new.
	n := text size.
	i := 1.
	[ i <= n ] whileTrue: [
		| ch |
		ch := text at: i.
		(self isWordChar: ch)
			ifTrue: [
				| start startsAlpha |
				start := i.
				startsAlpha := self isAlphaOrUnderscore: ch.
				i := i + 1.
				[ i <= n and: [ self isWordChar: (text at: i) ] ] whileTrue: [
					i := i + 1 ].
				startsAlpha ifTrue: [
					tokens add: (text copyFrom: start to: i - 1) ] ]
			ifFalse: [ i := i + 1 ] ].
	^ tokens
]

{ #category : 'scanning' }
LLVMIRVerifier class >> isAlphaOrUnderscore: aChar [

	| code |
	code := aChar asciiValue.
	^ (code >= 65 and: [ code <= 90 ])
		  or: [ (code >= 97 and: [ code <= 122 ])
		  or: [ aChar == $_ ] ]
]

{ #category : 'scanning' }
LLVMIRVerifier class >> isIrIdentChar: aChar [

	| code |
	code := aChar asciiValue.
	^ (code >= 48 and: [ code <= 57 ])
		  or: [ (code >= 65 and: [ code <= 90 ])
		  or: [ (code >= 97 and: [ code <= 122 ])
		  or: [ aChar == $_ or: [ aChar == $. or: [ aChar == $$ ] ] ] ] ]
]

{ #category : 'scanning' }
LLVMIRVerifier class >> isWordChar: aChar [

	| code |
	code := aChar asciiValue.
	^ (code >= 48 and: [ code <= 57 ])
		  or: [ (code >= 65 and: [ code <= 90 ])
		  or: [ (code >= 97 and: [ code <= 122 ])
		  or: [ aChar == $_ ] ] ]
]

{ #category : 'private - heartbeat' }
LLVMIRVerifier class >> matchBinOpI32: opWord in: ins [
	"Match `^(%[A-Za-z0-9_.$]+)\s*=\s*<opWord>\b(.*?)\bi32\s+(%[A-Za-z0-9_.$]+),\s*([0-9-]+)`.
	 Answer `{ dstVar . flagsTrimmed . srcVar . immString }` or nil."

	| assign lhs rhs p i32Hit h flags srcPair commaPos immStart immEnd |
	assign := self parseLhsAssignIn: ins.
	assign ifNil: [ ^ nil ].
	lhs := assign first.
	rhs := assign second.
	((rhs beginsWith: opWord) and: [
		 rhs size > opWord size and: [
			 (self isWordChar: (rhs at: opWord size + 1)) not ] ])
		ifFalse: [ ^ nil ].
	p := opWord size + 1.
	i32Hit := 0.
	[
		h := rhs findString: 'i32' startingAt: p.
		h > 0 and: [ i32Hit = 0 ] ] whileTrue: [
		((self isWordChar: (rhs at: h - 1)) not and: [
			 h + 3 <= rhs size and: [ (rhs at: h + 3) isSeparator ] ])
			ifTrue: [ i32Hit := h ]
			ifFalse: [ p := h + 1 ] ].
	i32Hit = 0 ifTrue: [ ^ nil ].
	flags := (rhs copyFrom: opWord size + 1 to: i32Hit - 1) trimBoth.
	p := self skipSeparatorsIn: rhs startingAt: i32Hit + 3.
	srcPair := self extractIrVarFrom: rhs startingAt: p.
	srcPair ifNil: [ ^ nil ].
	p := self skipSeparatorsIn: rhs startingAt: srcPair second.
	(p <= rhs size and: [ (rhs at: p) == $, ]) ifFalse: [ ^ nil ].
	commaPos := self skipSeparatorsIn: rhs startingAt: p + 1.
	immStart := commaPos.
	immEnd := immStart.
	[ immEnd <= rhs size and: [
		| c |
		c := rhs at: immEnd.
		c isDigit or: [ c == $- ] ] ] whileTrue: [ immEnd := immEnd + 1 ].
	immEnd > immStart ifFalse: [ ^ nil ].
	^ {
		  lhs.
		  flags.
		  srcPair first.
		  (rhs copyFrom: immStart to: immEnd - 1) }
]

{ #category : 'private - heartbeat' }
LLVMIRVerifier class >> matchHeartbeatIcmpZeroIn: ins [
	"Match `^%[A-Za-z0-9_.$]+\s*=\s*icmp\s+(slt|sle)\s+i32\s+(%[A-Za-z0-9_.$]+),\s*0\b`.
	 Answer compared `%var` or nil."

	| assign rhs p pred varPair |
	assign := self parseLhsAssignIn: ins.
	assign ifNil: [ ^ nil ].
	rhs := assign second.
	((rhs beginsWith: 'icmp') and: [
		 rhs size > 4 and: [ (rhs at: 5) isSeparator ] ]) ifFalse: [ ^ nil ].
	p := self skipSeparatorsIn: rhs startingAt: 5.
	pred := (rhs copyFrom: p to: ((p + 2) min: rhs size)).
	((pred = 'slt' or: [ pred = 'sle' ]) and: [
		 p + 3 <= rhs size and: [ (rhs at: p + 3) isSeparator ] ])
		ifFalse: [ ^ nil ].
	p := self skipSeparatorsIn: rhs startingAt: p + 3.
	((rhs copyFrom: p to: ((p + 2) min: rhs size)) = 'i32' and: [
		 p + 3 <= rhs size and: [ (rhs at: p + 3) isSeparator ] ])
		ifFalse: [ ^ nil ].
	p := self skipSeparatorsIn: rhs startingAt: p + 3.
	varPair := self extractIrVarFrom: rhs startingAt: p.
	varPair ifNil: [ ^ nil ].
	p := self skipSeparatorsIn: rhs startingAt: varPair second.
	(p <= rhs size and: [ (rhs at: p) == $, ]) ifFalse: [ ^ nil ].
	p := self skipSeparatorsIn: rhs startingAt: p + 1.
	(p <= rhs size and: [
		 (rhs at: p) == $0 and: [
			 p = rhs size or: [ (self isWordChar: (rhs at: p + 1)) not ] ] ])
		ifFalse: [ ^ nil ].
	^ varPair first
]

{ #category : 'private - heartbeat' }
LLVMIRVerifier class >> matchHeartbeatLoadIn: ins [
	"Match `^(%[A-Za-z0-9_.$]+)\s*=\s*load\s+i32,\s*ptr\s+@ioHeartbeatPollCountdown\b`.
	 Answer loaded `%var` or nil."

	| assign rhs p |
	(ins includesSubstring: '@ioHeartbeatPollCountdown') ifFalse: [ ^ nil ].
	assign := self parseLhsAssignIn: ins.
	assign ifNil: [ ^ nil ].
	rhs := assign second.
	((rhs beginsWith: 'load') and: [
		 rhs size > 4 and: [ (rhs at: 5) isSeparator ] ]) ifFalse: [ ^ nil ].
	p := self skipSeparatorsIn: rhs startingAt: 5.
	((rhs copyFrom: p to: ((p + 3) min: rhs size)) = 'i32,') ifFalse: [
		^ nil ].
	p := self skipSeparatorsIn: rhs startingAt: p + 4.
	((rhs copyFrom: p to: ((p + 2) min: rhs size)) = 'ptr' and: [
		 p + 3 <= rhs size and: [ (rhs at: p + 3) isSeparator ] ])
		ifFalse: [ ^ nil ].
	p := self skipSeparatorsIn: rhs startingAt: p + 3.
	(self
		 startsWithAtGlobal: '@ioHeartbeatPollCountdown'
		 in: rhs
		 at: p) ifFalse: [ ^ nil ].
	^ assign first
]

{ #category : 'private - heartbeat' }
LLVMIRVerifier class >> matchHeartbeatStoreIn: ins [
	"Match `^store\s+i32\s+(%[A-Za-z0-9_.$]+),\s*ptr\s+@ioHeartbeatPollCountdown\b`.
	 Answer stored `%var` or nil."

	| p varPair |
	(ins includesSubstring: '@ioHeartbeatPollCountdown') ifFalse: [ ^ nil ].
	((ins beginsWith: 'store') and: [
		 ins size > 5 and: [ (ins at: 6) isSeparator ] ]) ifFalse: [ ^ nil ].
	p := self skipSeparatorsIn: ins startingAt: 6.
	((ins copyFrom: p to: ((p + 2) min: ins size)) = 'i32' and: [
		 p + 3 <= ins size and: [ (ins at: p + 3) isSeparator ] ])
		ifFalse: [ ^ nil ].
	p := self skipSeparatorsIn: ins startingAt: p + 3.
	varPair := self extractIrVarFrom: ins startingAt: p.
	varPair ifNil: [ ^ nil ].
	p := self skipSeparatorsIn: ins startingAt: varPair second.
	(p <= ins size and: [ (ins at: p) == $, ]) ifFalse: [ ^ nil ].
	p := self skipSeparatorsIn: ins startingAt: p + 1.
	((ins copyFrom: p to: ((p + 2) min: ins size)) = 'ptr' and: [
		 p + 3 <= ins size and: [ (ins at: p + 3) isSeparator ] ])
		ifFalse: [ ^ nil ].
	p := self skipSeparatorsIn: ins startingAt: p + 3.
	(self
		 startsWithAtGlobal: '@ioHeartbeatPollCountdown'
		 in: ins
		 at: p) ifFalse: [ ^ nil ].
	^ varPair first
]

{ #category : 'parsing' }
LLVMIRVerifier class >> parseAttrGroupDefIn: s [
	"Match `^attributes\s+#(\d+)\s*=\s*\{(.*)\}`. Answer `{ gidInt . bodyString }` or nil."

	| p dStart gid lbrace rbrace |
	((s beginsWith: 'attributes') and: [
		 s size > 10 and: [ (s at: 11) isSeparator ] ]) ifFalse: [ ^ nil ].
	p := self skipSeparatorsIn: s startingAt: 11.
	(p < s size and: [ (s at: p) == $# and: [ (s at: p + 1) isDigit ] ])
		ifFalse: [ ^ nil ].
	dStart := p + 1.
	p := dStart.
	[ p <= s size and: [ (s at: p) isDigit ] ] whileTrue: [ p := p + 1 ].
	gid := (s copyFrom: dStart to: p - 1) asInteger.
	p := self skipSeparatorsIn: s startingAt: p.
	(p <= s size and: [ (s at: p) == $= ]) ifFalse: [ ^ nil ].
	p := self skipSeparatorsIn: s startingAt: p + 1.
	(p <= s size and: [ (s at: p) == ${ ]) ifFalse: [ ^ nil ].
	lbrace := p.
	rbrace := s lastIndexOf: $}.
	rbrace <= lbrace ifTrue: [ ^ nil ].
	^ { gid. (s copyFrom: lbrace + 1 to: rbrace - 1) }
]

{ #category : 'parsing' }
LLVMIRVerifier class >> parseCanonicalHeaderFile: canonicalPath [

	| ref text |
	ref := canonicalPath asFileReference.
	text := ref readStreamEncoded: 'utf8' do: [ :rs | rs contents ].
	^ self parseCanonicalHeaderText: text
]

{ #category : 'parsing' }
LLVMIRVerifier class >> parseCanonicalHeaderText: text [

	| dl tr pos n |
	dl := nil.
	tr := nil.
	n := text size.
	pos := 1.
	[ pos <= n ] whileTrue: [
		| lfIdx lineEnd raw s |
		lfIdx := text indexOf: Character lf startingAt: pos.
		lineEnd := lfIdx = 0
			           ifTrue: [ n ]
			           ifFalse: [
				           (lfIdx > pos and: [
					            (text at: lfIdx - 1) == Character cr ])
					           ifTrue: [ lfIdx - 2 ]
					           ifFalse: [ lfIdx - 1 ] ].
		raw := lineEnd >= pos
			       ifTrue: [ text copyFrom: pos to: lineEnd ]
			       ifFalse: [ '' ].
		pos := lfIdx = 0
			       ifTrue: [ n + 1 ]
			       ifFalse: [ lfIdx + 1 ].
		s := (self stripIrComment: raw) trimBoth.
		(s beginsWith: 'target datalayout')
			ifTrue: [
				(self parseTargetQuoteDirective: 'datalayout' in: s) ifNotNil: [
					:v | dl := v ] ]
			ifFalse: [
				(s beginsWith: 'target triple')
					ifTrue: [
						(self parseTargetQuoteDirective: 'triple' in: s) ifNotNil: [
							:v | tr := v ] ]
					ifFalse: [
						(s beginsWith: 'define ') ifTrue: [ ^ { dl. tr } ] ] ] ].
	^ { dl. tr }
]

{ #category : 'parsing' }
LLVMIRVerifier class >> parseDefineOrDeclareNameIn: s keyword: kw [
	"Match `^<kw>\b.*?@([A-Za-z0-9_.$]+)\s*\(`. Answer function/decl name or nil."

	| pos n hit |
	((s beginsWith: kw) and: [
		 s size > kw size and: [ (self isWordChar: (s at: kw size + 1)) not ] ])
		ifFalse: [ ^ nil ].
	n := s size.
	pos := kw size + 1.
	[
		hit := s indexOf: $@ startingAt: pos.
		hit > 0 ] whileTrue: [
		| idPair |
		idPair := self extractIrIdentFrom: s startingAt: hit + 1.
		idPair ifNotNil: [
			| afterId |
			afterId := self skipSeparatorsIn: s startingAt: idPair second.
			(afterId <= n and: [ (s at: afterId) == $( ]) ifTrue: [
				^ idPair first ] ].
		pos := hit + 1 ].
	^ nil
]

{ #category : 'parsing' }
LLVMIRVerifier class >> parseGlobalStartNameIn: s [
	"Match `^@([A-Za-z0-9_.$]+)\s*=`. Answer global name or nil."

	| idPair p |
	(s size > 2 and: [ s first == $@ ]) ifFalse: [ ^ nil ].
	idPair := self extractIrIdentFrom: s startingAt: 2.
	idPair ifNil: [ ^ nil ].
	p := self skipSeparatorsIn: s startingAt: idPair second.
	(p <= s size and: [ (s at: p) == $= ]) ifFalse: [ ^ nil ].
	^ idPair first
]

{ #category : 'parsing' }
LLVMIRVerifier class >> parseIrFile: filePath [

	| text |
	text := filePath asFileReference
		        readStreamEncoded: 'utf8'
		        do: [ :rs | rs contents ].
	^ self parseIrText: text
]

{ #category : 'parsing' }
LLVMIRVerifier class >> parseIrText: text [

	^ self new parseText: text
]

{ #category : 'scanning' }
LLVMIRVerifier class >> parseLhsAssignIn: s [
	"Match `^(%[A-Za-z0-9_.$]+)\s*=\s*(.*)$`. Answer `{ lhsVar . rhsTrimmed }` or nil."

	| varPair p |
	s isEmpty ifTrue: [ ^ nil ].
	s first == $% ifFalse: [ ^ nil ].
	varPair := self extractIrVarFrom: s startingAt: 1.
	varPair ifNil: [ ^ nil ].
	p := self skipSeparatorsIn: s startingAt: varPair second.
	(p <= s size and: [ (s at: p) == $= ]) ifFalse: [ ^ nil ].
	"Ensure `=` is not `==`"
	(p < s size and: [ (s at: p + 1) == $= ]) ifTrue: [ ^ nil ].
	p := self skipSeparatorsIn: s startingAt: p + 1.
	^ {
		  varPair first.
		  (p <= s size
			   ifTrue: [ s copyFrom: p to: s size ]
			   ifFalse: [ '' ]) }
]

{ #category : 'parsing' }
LLVMIRVerifier class >> parseTargetQuoteDirective: kindWord in: s [
	"Match `^target\s+<kindWord>\s*=\s*""([^""]*)""`. Answer quoted string or nil."

	| p q1 q2 |
	((s beginsWith: 'target') and: [
		 s size > 6 and: [ (s at: 7) isSeparator ] ]) ifFalse: [ ^ nil ].
	p := self skipSeparatorsIn: s startingAt: 7.
	((s copyFrom: p to: ((p + kindWord size - 1) min: s size)) = kindWord)
		ifFalse: [ ^ nil ].
	p := self skipSeparatorsIn: s startingAt: p + kindWord size.
	(p <= s size and: [ (s at: p) == $= ]) ifFalse: [ ^ nil ].
	p := self skipSeparatorsIn: s startingAt: p + 1.
	(p <= s size and: [ (s at: p) == $" ]) ifFalse: [ ^ nil ].
	q1 := p + 1.
	q2 := s indexOf: $" startingAt: q1.
	q2 = 0 ifTrue: [ ^ nil ].
	^ s copyFrom: q1 to: q2 - 1
]

{ #category : 'cli / programmatic' }
LLVMIRVerifier class >> runCliFromEnvironment [

	^ self runCliWithEnv: OSEnvironment current
]

{ #category : 'cli / programmatic' }
LLVMIRVerifier class >> runCliWithEnv: env [
	"Environment-driven entry point for `scripts/compile-aot-profile.sh --mode verify-ir`."

	| opts getOpt |
	getOpt := [ :key |
		| v |
		v := env at: key ifAbsent: [ '' ].
		v isEmpty
			ifTrue: [ nil ]
			ifFalse: [ v ] ].
	opts := Dictionary new.
	opts at: #selfTest put: ((env at: 'AOT_VERIFY_SELF_TEST' ifAbsent: [ '0' ]) = '1').
	opts at: #mutateReal put: ((env at: 'AOT_VERIFY_MUTATE_REAL' ifAbsent: [ '0' ]) = '1').
	opts at: #noSimd put: ((env at: 'AOT_VERIFY_NO_SIMD' ifAbsent: [ '0' ]) = '1').
	(getOpt value: 'AOT_VERIFY_MODE') ifNotNil: [ :v | opts at: #mode put: v ].
	(getOpt value: 'AOT_VERIFY_INPUTS_FILE') ifNotNil: [ :f |
		| lines |
		lines := (f asFileReference
			          readStreamEncoded: 'utf8'
			          do: [ :rs | rs contents ]) lines reject: [ :ln | ln isEmpty ].
		lines ifNotEmpty: [ opts at: #inputPaths put: lines ] ].
	(opts includesKey: #inputPaths) ifFalse: [
		(getOpt value: 'AOT_VERIFY_INPUT') ifNotNil: [ :v |
			opts at: #inputPath put: v ] ].
	(getOpt value: 'AOT_ARCH') ifNotNil: [ :v | opts at: #arch put: v ].
	(getOpt value: 'AOT_TARGET') ifNotNil: [ :v | opts at: #target put: v ].
	(getOpt value: 'AOT_CANONICAL_PATH') ifNotNil: [ :v | opts at: #canonicalPath put: v ].
	(getOpt value: 'AOT_REPO_ROOT') ifNotNil: [ :v | opts at: #repoRoot put: v ].
	(getOpt value: 'AOT_HEADER_PATH') ifNotNil: [ :v | opts at: #headerPath put: v ].
	(getOpt value: 'AOT_JIT_INC_PATH') ifNotNil: [ :v | opts at: #jitIncPath put: v ].
	(getOpt value: 'AOT_OBJECT_PATH') ifNotNil: [ :v | opts at: #objectPath put: v ].
	(getOpt value: 'AOT_DISASM_PATH') ifNotNil: [ :v | opts at: #disasmPath put: v ].
	(getOpt value: 'AOT_STAMP_PATH') ifNotNil: [ :v | opts at: #stampPath put: v ].
	^ self runWithOptions: opts
]

{ #category : 'cli / programmatic' }
LLVMIRVerifier class >> runMutateRealForMode: modeString options: optionsDict [

	^ LLVMIRVerifierSelfTests
		  runMutateRealForMode: modeString
		  options: optionsDict
]

{ #category : 'cli / programmatic' }
LLVMIRVerifier class >> runMutateRealForMode: modeString options: optionsDict stdout: outStream stderr: errStream [

	^ LLVMIRVerifierSelfTests
		  runMutateRealForMode: modeString
		  options: optionsDict
		  stdout: outStream
		  stderr: errStream
]

{ #category : 'cli / programmatic' }
LLVMIRVerifier class >> runSelfTest [

	^ LLVMIRVerifierSelfTests runSelfTest
]

{ #category : 'cli / programmatic' }
LLVMIRVerifier class >> runSelfTestOnStdout: outStream stderr: errStream [

	^ LLVMIRVerifierSelfTests
		  runSelfTestOnStdout: outStream
		  stderr: errStream
]

{ #category : 'cli / programmatic' }
LLVMIRVerifier class >> runWithOptions: optionsDict [

	^ self
		  runWithOptions: optionsDict
		  stdout: Stdio stdout
		  stderr: Stdio stderr
]

{ #category : 'cli / programmatic' }
LLVMIRVerifier class >> runWithOptions: optionsDict stdout: outStream stderr: errStream [
	"Execute verify_ir mode (`--self-test`, `--mutate-real`, or one of the 5 verification modes)
	 across one or more inputs. Writes `stampPath` if and only if every input passes with zero
	 violations (removing any pre-existing stamp file before verification so a failing multi-input
	 run never leaves a stale or partial stamp). Signals an Error on failure (unless
	 `raiseOnError` is false) so CLI drivers exit non-zero cleanly."

	| stampPath raiseOnError mode arch target inputItems allErrors lastStats lastStatStr label |
	stampPath := optionsDict at: #stampPath ifAbsent: [ nil ].
	raiseOnError := optionsDict at: #raiseOnError ifAbsent: [ true ].
	(stampPath notNil and: [ stampPath isNotEmpty ]) ifTrue: [
		stampPath asFileReference ensureDelete ].

	(optionsDict at: #selfTest ifAbsent: [ false ]) ifTrue: [
		| res |
		res := self runSelfTestOnStdout: outStream stderr: errStream.
		(res second > 0 and: [ raiseOnError ]) ifTrue: [
			self error:
				'verify_ir --self-test failed (' , res second printString , ' failed)' ].
		^ res ].

	mode := optionsDict at: #mode ifAbsent: [ nil ].
	inputItems := self extractInputItemsFromOptions: optionsDict.
	(mode isNil or: [ inputItems isEmpty ]) ifTrue: [
		self error: '--mode and input .ll file are required (unless --self-test)' ].
	arch := optionsDict at: #arch ifAbsent: [ nil ].
	target := optionsDict at: #target ifAbsent: [ nil ].
	((#( 'pass1-native' 'pass2-stencils' ) includes: mode) and: [ arch isNil ])
		ifTrue: [ self error: '--mode ' , mode , ' requires --arch x86_64|aarch64' ].
	((#( 'pass3-aot' 'simd-prims' ) includes: mode) and: [ target isNil ])
		ifTrue: [ self error: '--mode ' , mode , ' requires --target x86_64|aarch64|wasm64' ].

	(optionsDict at: #mutateReal ifAbsent: [ false ]) ifTrue: [
		^ self
			  runMutateRealItems: inputItems
			  mode: mode
			  options: optionsDict
			  raiseOnError: raiseOnError
			  stdout: outStream
			  stderr: errStream ].

	label := mode.
	arch
		ifNotNil: [ label := label , '/' , arch ]
		ifNil: [ target ifNotNil: [ label := label , '/' , target ] ].

	allErrors := OrderedCollection new.
	lastStats := Dictionary new.
	lastStatStr := ''.
	inputItems do: [ :item |
		| singleRes |
		singleRes := self
			             verifySingleInputPath: item first
			             irText: item second
			             label: label
			             mode: mode
			             arch: arch
			             target: target
			             options: optionsDict
			             stdout: outStream
			             stderr: errStream.
		allErrors addAll: singleRes first.
		lastStats := singleRes second.
		lastStatStr := singleRes third ].

	allErrors ifNotEmpty: [
		raiseOnError ifTrue: [
			self error:
				'verify_ir [' , label , '] FAILED (' , allErrors size printString
				, ' violation(s))' ].
		^ { allErrors asArray. lastStats } ].

	(stampPath notNil and: [ stampPath isNotEmpty ]) ifTrue: [
		| stampRef |
		stampRef := stampPath asFileReference.
		stampRef parent ensureCreateDirectory.
		stampRef ensureDelete.
		stampRef binaryWriteStreamDo: [ :ws |
			ws nextPutAll: ('OK [' , label , '] ' , lastStatStr , String lf) utf8Encoded ] ].
	^ { #(  ). lastStats }
]

{ #category : 'private - cli' }
LLVMIRVerifier class >> extractInputItemsFromOptions: optionsDict [

	| items multi single irText normPath |
	items := OrderedCollection new.
	normPath := [ :p |
		p isString
			ifTrue: [ p ]
			ifFalse: [ p pathString ] ].
	multi := optionsDict
		         at: #inputPaths
		         ifAbsent: [ optionsDict at: #inputs ifAbsent: [ nil ] ].
	(multi notNil and: [ multi isNotEmpty ]) ifTrue: [
		multi do: [ :p | items add: { (normPath value: p). nil } ].
		^ items ].
	single := optionsDict at: #inputPath ifAbsent: [ nil ].
	irText := optionsDict at: #irText ifAbsent: [ nil ].
	(single notNil or: [ irText notNil ]) ifTrue: [
		items add: {
				(single ifNotNil: [ normPath value: single ]).
				irText } ].
	^ items
]

{ #category : 'private - cli' }
LLVMIRVerifier class >> runMutateRealItems: inputItems mode: mode options: optionsDict raiseOnError: raiseOnError stdout: outStream stderr: errStream [

	| totalCaught totalMissed |
	totalCaught := 0.
	totalMissed := 0.
	inputItems do: [ :item |
		| itemOpts res |
		itemOpts := optionsDict copy.
		item first ifNotNil: [ :ip | itemOpts at: #inputPath put: ip ].
		item second ifNotNil: [ :it | itemOpts at: #irText put: it ].
		res := self
			       runMutateRealForMode: mode
			       options: itemOpts
			       stdout: outStream
			       stderr: errStream.
		totalCaught := totalCaught + res first.
		totalMissed := totalMissed + res second ].
	(totalMissed > 0 and: [ raiseOnError ]) ifTrue: [
		self error:
			'verify_ir --mutate-real [' , mode , '] missed '
			, totalMissed printString , ' mutation(s)' ].
	^ { totalCaught. totalMissed }
]

{ #category : 'private - cli' }
LLVMIRVerifier class >> verifySingleInputPath: inputPath irText: givenIrText label: label mode: mode arch: arch target: target options: optionsDict stdout: outStream stderr: errStream [

	| irText mod canonical repoRoot statOrder stats errors statStr |
	irText := givenIrText ifNil: [
		          inputPath asFileReference
			          readStreamEncoded: 'utf8'
			          do: [ :rs | rs contents ] ].
	mod := self parseIrText: irText.
	canonical := optionsDict at: #canonicalPath ifAbsent: [ nil ].
	repoRoot := optionsDict at: #repoRoot ifAbsent: [ nil ].
	statOrder := OrderedCollection new.
	stats := Dictionary new.
	errors := OrderedCollection new.

	self
		dispatchVerifyMode: mode
		module: mod
		arch: arch
		target: target
		canonicalPath: canonical
		repoRoot: repoRoot
		options: optionsDict
		errors: errors
		stats: stats
		statOrder: statOrder
		warningStream: errStream.

	errors ifNotEmpty: [
		errStream
			nextPutAll: 'verify_ir [' , label , '] FAILED ('
				, errors size printString , ' violation(s)) on '
				, (inputPath ifNil: [ '<memory>' ]) , ':';
			lf.
		(errors first: (50 min: errors size)) do: [ :e |
			errStream
				nextPutAll: '  - ';
				nextPutAll: e;
				lf ].
		errors size > 50 ifTrue: [
			errStream
				nextPutAll: '  ... (' , (errors size - 50) printString , ' more)';
				lf ].
		errStream flush.
		^ { errors asArray. stats. '' } ].

	statStr := ', ' join: (statOrder collect: [ :k |
		            k , '=' , (stats at: k) printString ]).
	outStream
		nextPutAll: 'verify_ir [' , label , '] OK (' , statStr , ')';
		lf;
		flush.
	^ { #(  ). stats. statStr }
]

{ #category : 'scanning' }
LLVMIRVerifier class >> skipSeparatorsIn: aString startingAt: startIdx [

	| i n |
	n := aString size.
	i := startIdx.
	[ i <= n and: [ (aString at: i) isSeparator ] ] whileTrue: [ i := i + 1 ].
	^ i
]

{ #category : 'scanning' }
LLVMIRVerifier class >> startsWithAtGlobal: globalToken in: aString at: startIdx [
	"True iff aString starts with globalToken at startIdx followed by end-of-string or non-ident char."

	| endIdx |
	endIdx := startIdx + globalToken size - 1.
	endIdx > aString size ifTrue: [ ^ false ].
	1 to: globalToken size do: [ :k |
		(aString at: startIdx + k - 1) == (globalToken at: k) ifFalse: [
			^ false ] ].
	^ endIdx = aString size or: [
		  (self isIrIdentChar: (aString at: endIdx + 1)) not ]
]

{ #category : 'scanning' }
LLVMIRVerifier class >> stripCComments: aText [

	| i n |
	n := aText size.
	i := 1.
	^ String new: n streamContents: [ :out |
		  [ i <= n ] whileTrue: [
			  | ch |
			  ch := aText at: i.
			  ch == $"
				  ifTrue: [
					  | inStr |
					  out nextPut: ch.
					  i := i + 1.
					  inStr := true.
					  [ i <= n and: [ inStr ] ] whileTrue: [
						  | c2 |
						  c2 := aText at: i.
						  out nextPut: c2.
						  (c2 == $\ and: [ i < n ])
							  ifTrue: [
								  out nextPut: (aText at: i + 1).
								  i := i + 2 ]
							  ifFalse: [
								  i := i + 1.
								  c2 == $" ifTrue: [ inStr := false ] ] ] ]
				  ifFalse: [
					  (ch == $/ and: [ i < n and: [ (aText at: i + 1) == $/ ] ])
						  ifTrue: [
							  i := i + 2.
							  [ i <= n and: [ (aText at: i) ~~ Character lf ] ]
								  whileTrue: [ i := i + 1 ] ]
						  ifFalse: [
							  (ch == $/ and: [
								   i < n and: [ (aText at: i + 1) == $* ] ])
								  ifTrue: [
									  i := i + 2.
									  [
										  i < n and: [
											  ((aText at: i) == $* and: [
												   (aText at: i + 1) == $/ ]) not ] ]
										  whileTrue: [
											  (aText at: i) == Character lf ifTrue: [
												  out nextPut: Character lf ].
											  i := i + 1 ].
									  i := i + 2 ]
								  ifFalse: [
									  out nextPut: ch.
									  i := i + 1 ] ] ] ] ]
]

{ #category : 'scanning' }
LLVMIRVerifier class >> stripIrComment: aLine [

	| inQuote i n |
	(aLine includes: $;) ifFalse: [ ^ aLine ].
	inQuote := false.
	i := 1.
	n := aLine size.
	[ i <= n ] whileTrue: [
		| ch |
		ch := aLine at: i.
		(ch == $\ and: [ inQuote ])
			ifTrue: [ i := i + 2 ]
			ifFalse: [
				ch == $"
					ifTrue: [ inQuote := inQuote not ]
					ifFalse: [
						(ch == $; and: [ inQuote not ]) ifTrue: [
							^ aLine copyFrom: 1 to: i - 1 ] ].
				i := i + 1 ] ].
	^ aLine
]

{ #category : 'scanning' }
LLVMIRVerifier class >> stripQuotedStrings: aText [

	| inQuote i n |
	(aText includes: $") ifFalse: [ ^ aText ].
	inQuote := false.
	i := 1.
	n := aText size.
	^ String new: n streamContents: [ :out |
		  [ i <= n ] whileTrue: [
			  | ch |
			  ch := aText at: i.
			  (ch == $\ and: [ inQuote ])
				  ifTrue: [ i := i + 2 ]
				  ifFalse: [
					  ch == $"
						  ifTrue: [
							  inQuote := inQuote not.
							  out nextPut: $" ]
						  ifFalse: [ inQuote ifFalse: [ out nextPut: ch ] ].
					  i := i + 1 ] ] ]
]

{ #category : 'scanning' }
LLVMIRVerifier class >> stripTrailingDbgMetadata: aLine [
	"Strip trailing `,\s*!dbg\s+!\d+$` from an instruction line."

	| commaIdx tail rest |
	(aLine includesSubstring: '!dbg') ifFalse: [ ^ aLine ].
	commaIdx := aLine lastIndexOf: $,.
	commaIdx = 0 ifTrue: [ ^ aLine ].
	tail := (aLine copyFrom: commaIdx + 1 to: aLine size) trimLeft.
	(tail beginsWith: '!dbg') ifFalse: [ ^ aLine ].
	rest := (tail copyFrom: 5 to: tail size) trimLeft.
	(rest size >= 2 and: [
		 rest first == $! and: [
			 (2 to: rest size) allSatisfy: [ :k | (rest at: k) isDigit ] ] ])
		ifFalse: [ ^ aLine ].
	^ aLine copyFrom: 1 to: commaIdx - 1
]

{ #category : 'private - dispatch' }
LLVMIRVerifier class >> dispatchVerifyMode: mode module: mod arch: arch target: target canonicalPath: canonical repoRoot: repoRoot options: optionsDict errors: errors stats: stats statOrder: statOrder warningStream: warnStream [

	| pair mergeStats |
	mergeStats := [ :dict :keys |
		keys do: [ :k |
			(dict includesKey: k) ifTrue: [
				(statOrder includes: k) ifFalse: [ statOrder add: k ].
				stats at: k put: (dict at: k) ] ] ].
	mode = 'pass1-native' ifTrue: [
		pair := LLVMIRVerifierPass1And2
			        verifyPass1NativeOn: mod
			        arch: arch
			        canonicalPath: canonical
			        repoRoot: repoRoot
			        warningStream: warnStream.
		errors addAll: pair first.
		mergeStats
			value: pair second
			value: #( 'heartbeat_refs' 'heartbeat_loads' 'vm_h_handlers' 'handler_cc_fns' 'musttail_calls' 'allocas_in_handlers' ).
		^ self ].
	mode = 'pass1-wasm' ifTrue: [
		pair := LLVMIRVerifierPass1And2
			        verifyPass1WasmOn: mod
			        canonicalPath: canonical
			        strictHeartbeatSites: true
			        repoRoot: repoRoot
			        warningStream: warnStream.
		errors addAll: pair first.
		mergeStats
			value: pair second
			value: #( 'heartbeat_refs' 'heartbeat_loads' 'switch_cases' 'keep_barriers' ).
		^ self ].
	mode = 'pass2-stencils' ifTrue: [
		| hdrPath jitPath |
		pair := LLVMIRVerifierPass1And2 verifyPass2StencilsLlOn: mod arch: arch.
		errors addAll: pair first.
		mergeStats value: pair second value: #( 'heartbeat_refs' 'heartbeat_loads' 'rsb_calls' ).
		hdrPath := optionsDict at: #headerPath ifAbsent: [ nil ].
		(hdrPath notNil and: [ hdrPath isNotEmpty ]) ifTrue: [
			| hdrTxt jitTxt hPair |
			hdrTxt := hdrPath asFileReference readStreamEncoded: 'utf8' do: [ :rs | rs contents ].
			jitPath := optionsDict at: #jitIncPath ifAbsent: [ nil ].
			jitTxt := (jitPath notNil and: [ jitPath isNotEmpty ])
				          ifTrue: [ jitPath asFileReference readStreamEncoded: 'utf8' do: [ :rs | rs contents ] ]
				          ifFalse: [ nil ].
			hPair := LLVMIRVerifierPass1And2
				         verifyPass2StencilsHeader: hdrTxt
				         arch: arch
				         jitIncText: jitTxt.
			errors addAll: hPair first.
			mergeStats
				value: hPair second
				value: #( 'stencils' 'total_relocs' 'hole_cold_stencils' 'tstbr14_cold' 'got_relocs' ) ].
		^ self ].
	mode = 'pass3-aot' ifTrue: [
		pair := LLVMIRVerifierPass3AndSimd
			        verifyPass3AotOn: mod
			        target: target
			        canonicalPath: canonical.
		errors addAll: pair first.
		mergeStats
			value: pair second
			value: #( 'heartbeat_refs' 'heartbeat_loads' 'aot_fns' 'epoch_helpers_ok' 'safepoint_blocks' 'aot_events_calls' 'aot_table_entries' ).
		^ self ].
	mode = 'simd-prims' ifTrue: [
		| expectSimd objPath disText disPath |
		expectSimd := (optionsDict at: #noSimd ifAbsent: [ false ]) not.
		pair := LLVMIRVerifierPass3AndSimd
			        verifySimdPrimsLlOn: mod
			        target: target
			        expectSimd: expectSimd.
		errors addAll: pair first.
		mergeStats value: pair second value: #( 'kernels' 'vec_i8' 'vec_f32' 'vec_f64' 'vec_i32' ).
		objPath := optionsDict at: #objectPath ifAbsent: [ nil ].
		disText := optionsDict at: #disasmText ifAbsent: [ nil ].
		disPath := optionsDict at: #disasmPath ifAbsent: [ nil ].
		(disText isNil and: [ disPath notNil and: [ disPath isNotEmpty ] ]) ifTrue: [
			disText := disPath asFileReference readStreamEncoded: 'utf8' do: [ :rs | rs contents ] ].
		(expectSimd and: [
			 (disText notNil and: [ disText isNotEmpty ]) or: [
				 objPath notNil and: [ objPath isNotEmpty ] ] ]) ifTrue: [
			| oPair |
			oPair := LLVMIRVerifierPass3AndSimd
				         verifySimdPrimsObjectFile: objPath
				         target: target
				         disasmText: disText
				         expectSimd: expectSimd.
			errors addAll: oPair first.
			mergeStats
				value: oPair second
				value: #( 'sse2_verified' 'neon_verified' 'wasm_simd128_verified' ) ].
		^ self ].
	self error: 'Unknown verify_ir mode: ' , mode printString
]

{ #category : 'private - heartbeat' }
LLVMIRVerifier class >> verifyHeartbeatLoadVar: v atIndex: idx lineNo: lineno block: blk inInsns: allInsns fnName: fnName matchedStoreLines: matchedStoreLines validLoadBlocks: validLoadBlocks errors: errors [

	| uses subVars subLn sv svUses storeLns hasCmp |
	uses := OrderedCollection new.
	idx + 1 to: allInsns size do: [ :j |
		| t2 ins2 |
		t2 := allInsns at: j.
		ins2 := t2 third.
		(self containsIrToken: v in: ins2) ifTrue: [
			uses add: { t2 second. ins2 } ] ].
	uses isEmpty ifTrue: [
		errors add:
			'L' , lineno printString , ' (@' , fnName , '): load ' , v
			, ' from @ioHeartbeatPollCountdown has no uses'.
		^ self ].
	subVars := OrderedCollection new.
	uses do: [ :uPair |
		| ln2 ins2 sm am |
		ln2 := uPair first.
		ins2 := uPair second.
		sm := self matchBinOpI32: 'sub' in: ins2.
		(sm notNil and: [
			 sm third = v and: [
				 (sm fourth allSatisfy: [ :c | c isDigit ]) and: [
					 sm fourth asInteger >= 1 ] ] ])
			ifTrue: [
				| flags |
				flags := sm second.
				((flags includesSubstring: 'nsw') or: [
					 flags includesSubstring: 'nuw' ]) ifTrue: [
					errors add:
						'L' , ln2 printString , ' (@' , fnName , '): forbidden `'
						, flags , '` on @ioHeartbeatPollCountdown decrement: ' , ins2 ].
				subVars add: { ln2. sm first } ]
			ifFalse: [
				am := self matchBinOpI32: 'add' in: ins2.
				(am notNil and: [
					 am third = v and: [ am fourth beginsWith: '-' ] ])
					ifTrue: [
						errors add:
							'L' , ln2 printString , ' (@' , fnName
							, '): @ioHeartbeatPollCountdown uses `add ... ' , am fourth
							, '` instead of wrapping `sub i32 %v, K`: ' , ins2 ]
					ifFalse: [
						errors add:
							'L' , ln2 printString , ' (@' , fnName
							, '): unexpected use of @ioHeartbeatPollCountdown load '
							, v , ': ' , ins2 ] ] ].
	subVars size = 1 ifFalse: [
		errors add:
			'L' , lineno printString , ' (@' , fnName
			, '): @ioHeartbeatPollCountdown load ' , v
			, ' expected 1 wrapping `sub i32 ' , v , ', K`, found '
			, subVars size printString.
		^ self ].
	subLn := subVars first first.
	sv := subVars first second.
	svUses := OrderedCollection new.
	idx + 1 to: allInsns size do: [ :j |
		| t3 ins3 |
		t3 := allInsns at: j.
		ins3 := t3 third.
		((self containsIrToken: sv in: ins3) and: [
			 (ins3 beginsWith: sv , ' =') not ]) ifTrue: [
			svUses add: { t3 second. ins3 } ] ].
	storeLns := OrderedCollection new.
	hasCmp := false.
	svUses do: [ :su |
		| stVar cmpVar |
		stVar := self matchHeartbeatStoreIn: su second.
		stVar = sv ifTrue: [ storeLns add: su first ].
		cmpVar := self matchHeartbeatIcmpZeroIn: su second.
		cmpVar = sv ifTrue: [ hasCmp := true ] ].
	storeLns isEmpty
		ifTrue: [
			errors add:
				'L' , subLn printString , ' (@' , fnName
				, '): decremented heartbeat ' , sv
				, ' is never stored back to @ioHeartbeatPollCountdown' ]
		ifFalse: [ matchedStoreLines addAll: storeLns ].
	hasCmp ifFalse: [
		errors add:
			'L' , subLn printString , ' (@' , fnName
			, '): decremented heartbeat ' , sv
			, ' is never compared via `icmp slt/sle i32 ' , sv , ', 0`' ].
	(storeLns isNotEmpty and: [ hasCmp ]) ifTrue: [
		validLoadBlocks add: blk ]
]

{ #category : 'verification modes' }
LLVMIRVerifier class >> verifyPass1NativeIr: irTextOrModule arch: archString canonicalPath: canonicalPathOrNil [

	^ LLVMIRVerifierPass1And2
		  verifyPass1NativeOn: (self ensureModule: irTextOrModule)
		  arch: archString
		  canonicalPath: canonicalPathOrNil
]

{ #category : 'verification modes' }
LLVMIRVerifier class >> verifyPass1NativeIr: irTextOrModule arch: archString canonicalPath: canonicalPathOrNil repoRoot: repoRootOrNil [

	^ LLVMIRVerifierPass1And2
		  verifyPass1NativeOn: (self ensureModule: irTextOrModule)
		  arch: archString
		  canonicalPath: canonicalPathOrNil
		  repoRoot: repoRootOrNil
		  warningStream: Stdio stderr
]

{ #category : 'verification modes' }
LLVMIRVerifier class >> verifyPass1WasmIr: irTextOrModule canonicalPath: canonicalPathOrNil [

	^ LLVMIRVerifierPass1And2
		  verifyPass1WasmOn: (self ensureModule: irTextOrModule)
		  canonicalPath: canonicalPathOrNil
]

{ #category : 'verification modes' }
LLVMIRVerifier class >> verifyPass2StencilsHeader: hdrString arch: archString [

	^ LLVMIRVerifierPass1And2
		  verifyPass2StencilsHeader: hdrString
		  arch: archString
		  jitIncText: nil
]

{ #category : 'verification modes' }
LLVMIRVerifier class >> verifyPass2StencilsHeader: hdrString arch: archString jitIncText: jitIncOrNil [

	^ LLVMIRVerifierPass1And2
		  verifyPass2StencilsHeader: hdrString
		  arch: archString
		  jitIncText: jitIncOrNil
]

{ #category : 'verification modes' }
LLVMIRVerifier class >> verifyPass2StencilsIr: irTextOrModule arch: archString [

	^ LLVMIRVerifierPass1And2
		  verifyPass2StencilsLlOn: (self ensureModule: irTextOrModule)
		  arch: archString
]

{ #category : 'verification modes' }
LLVMIRVerifier class >> verifyPass3AotIr: irTextOrModule target: targetString canonicalPath: canonicalPathOrNil [

	^ LLVMIRVerifierPass3AndSimd
		  verifyPass3AotOn: (self ensureModule: irTextOrModule)
		  target: targetString
		  canonicalPath: canonicalPathOrNil
]

{ #category : 'verification modes' }
LLVMIRVerifier class >> verifySimdPrimsDisasm: disasmString target: targetString [

	^ LLVMIRVerifierPass3AndSimd
		  verifySimdPrimsDisasm: disasmString
		  target: targetString
]

{ #category : 'verification modes' }
LLVMIRVerifier class >> verifySimdPrimsIr: irTextOrModule target: targetString expectSimd: aBoolean [

	^ LLVMIRVerifierPass3AndSimd
		  verifySimdPrimsLlOn: (self ensureModule: irTextOrModule)
		  target: targetString
		  expectSimd: aBoolean
]

{ #category : 'verification modes' }
LLVMIRVerifier class >> verifySimdPrimsObjectBytes: elfBytes target: targetString [

	^ LLVMIRVerifierPass3AndSimd
		  verifySimdPrimsObjectBytes: elfBytes
		  target: targetString
]

{ #category : 'verification modes' }
LLVMIRVerifier class >> verifySimdPrimsObjectFile: objPath target: targetString disasmText: disasmOrNil expectSimd: aBoolean [

	^ LLVMIRVerifierPass3AndSimd
		  verifySimdPrimsObjectFile: objPath
		  target: targetString
		  disasmText: disasmOrNil
		  expectSimd: aBoolean
]

{ #category : 'accessing' }
LLVMIRVerifier >> attrGroupLines [

	^ attrGroupLines
]

{ #category : 'accessing' }
LLVMIRVerifier >> attrGroups [

	^ attrGroups
]

{ #category : 'accessing' }
LLVMIRVerifier >> datalayout [

	^ datalayout
]

{ #category : 'accessing' }
LLVMIRVerifier >> declOrder [

	^ declOrder
]

{ #category : 'accessing' }
LLVMIRVerifier >> decls [

	^ decls
]

{ #category : 'attributes' }
LLVMIRVerifier >> effectiveAttrsFor: inlineAttrs groups: groupIds [

	| res |
	res := inlineAttrs copy.
	groupIds do: [ :gid |
		(attrGroups at: gid ifAbsent: [ nil ]) ifNotNil: [ :grpSet |
			res addAll: grpSet ] ].
	^ res
]

{ #category : 'accessing' }
LLVMIRVerifier >> funcOrder [

	^ funcOrder
]

{ #category : 'accessing' }
LLVMIRVerifier >> funcs [

	^ funcs
]

{ #category : 'accessing' }
LLVMIRVerifier >> globalsRaw [

	^ globalsRaw
]

{ #category : 'initialization' }
LLVMIRVerifier >> initialize [

	super initialize.
	datalayout := nil.
	triple := nil.
	attrGroups := Dictionary new.
	attrGroupLines := Dictionary new.
	decls := Dictionary new.
	declOrder := OrderedCollection new.
	funcs := Dictionary new.
	funcOrder := OrderedCollection new.
	globalsRaw := Dictionary new.
	moduleAsmLines := OrderedCollection new.
	nounwindInstLines := OrderedCollection new
]

{ #category : 'accessing' }
LLVMIRVerifier >> moduleAsmLines [

	^ moduleAsmLines
]

{ #category : 'accessing' }
LLVMIRVerifier >> nounwindInstLines [

	^ nounwindInstLines
]

{ #category : 'parsing' }
LLVMIRVerifier >> parseFunctionLine: s lineNo: lineno into: curFn currentBlock: curBlk [
	"Process one non-empty stripped line inside a function body. Answer updated curBlk or nil if `}` ended the function."

	| lbl |
	s = '}' ifTrue: [ ^ nil ].
	(s size > 1 and: [
		 s last == $: and: [
			 (1 to: s size - 1) allSatisfy: [ :k |
				 self class isIrIdentChar: (s at: k) ] ] ]) ifTrue: [
		lbl := s copyFrom: 1 to: s size - 1.
		((curFn at: #blocks) includesKey: lbl) ifFalse: [
			(curFn at: #blockOrder) add: lbl.
			(curFn at: #blocks) at: lbl put: OrderedCollection new ].
		^ lbl ].
	((curFn at: #blocks) at: curBlk) add: {
			lineno.
			(self class stripTrailingDbgMetadata: s) }.
	^ curBlk
]

{ #category : 'parsing' }
LLVMIRVerifier >> parseText: text [

	| curFn curBlk curGlobal lineno pos n |
	curFn := nil.
	curBlk := 'entry'.
	curGlobal := nil.
	lineno := 0.
	n := text size.
	pos := 1.

	[ pos <= n ] whileTrue: [
		| lfIdx lineEnd raw clean s |
		lfIdx := text indexOf: Character lf startingAt: pos.
		lineEnd := lfIdx = 0
			           ifTrue: [ n ]
			           ifFalse: [
				           (lfIdx > pos and: [
					            (text at: lfIdx - 1) == Character cr ])
					           ifTrue: [ lfIdx - 2 ]
					           ifFalse: [ lfIdx - 1 ] ].
		raw := lineEnd >= pos
			       ifTrue: [ text copyFrom: pos to: lineEnd ]
			       ifFalse: [ '' ].
		pos := lfIdx = 0
			       ifTrue: [ n + 1 ]
			       ifFalse: [ lfIdx + 1 ].
		lineno := lineno + 1.

		clean := (self class stripIrComment: raw) trimRight.
		(clean includesSubstring: 'nounwind') ifTrue: [
			self recordNounwindLineIfInstruction: clean lineNo: lineno ].
		s := clean trimBoth.
		s isEmpty ifFalse: [
			(s beginsWith: 'module asm') ifTrue: [ moduleAsmLines add: clean ].
			curGlobal
				ifNotNil: [
					curGlobal := self
						             accumulateGlobal: curGlobal
						             withLine: s ]
				ifNil: [
					curFn
						ifNil: [
							| topRes |
							topRes := self parseTopLevelLine: s lineNo: lineno.
							curFn := topRes first.
							curFn ifNotNil: [ curBlk := 'entry' ].
							curGlobal := topRes second ]
						ifNotNil: [
							curBlk := self
								          parseFunctionLine: s
								          lineNo: lineno
								          into: curFn
								          currentBlock: curBlk.
							curBlk ifNil: [
								curFn := nil.
								curBlk := 'entry' ] ] ] ] ].
	^ self
]

{ #category : 'parsing' }
LLVMIRVerifier >> parseTopLevelLine: s lineNo: lineno [
	"Process one top-level non-empty IR line. Answer `{ newCurFnOrNil . newCurGlobalOrNil }`."

	| cls |
	cls := self class.
	(s beginsWith: 'target datalayout') ifTrue: [
		(cls parseTargetQuoteDirective: 'datalayout' in: s) ifNotNil: [ :v |
			datalayout := v ].
		^ #( nil nil ) ].
	(s beginsWith: 'target triple') ifTrue: [
		(cls parseTargetQuoteDirective: 'triple' in: s) ifNotNil: [ :v |
			triple := v ].
		^ #( nil nil ) ].
	(s beginsWith: 'attributes ') ifTrue: [
		(cls parseAttrGroupDefIn: s) ifNotNil: [ :pair |
			| gid body |
			gid := pair first.
			body := cls stripQuotedStrings: pair second.
			attrGroups at: gid put: (cls extractWordTokensFrom: body).
			attrGroupLines at: gid put: { lineno. s } ].
		^ #( nil nil ) ].
	(s beginsWith: 'declare ') ifTrue: [
		(cls parseDefineOrDeclareNameIn: s keyword: 'declare') ifNotNil: [ :name |
			| ag |
			ag := cls extractInlineAttrsAndGroupsFrom: s.
			(decls includesKey: name) ifFalse: [ declOrder add: name ].
			decls
				at: name
				put: (IdentityDictionary new
						 at: #name put: name;
						 at: #line put: s;
						 at: #lineNo put: lineno;
						 at: #cc put: (cls extractCcFromHeader: s);
						 at: #attrs put: ag first;
						 at: #attrGroups put: ag second;
						 yourself) ].
		^ #( nil nil ) ].
	(s beginsWith: 'define ') ifTrue: [
		(cls parseDefineOrDeclareNameIn: s keyword: 'define') ifNotNil: [ :name |
			| ag fn blocks |
			ag := cls extractInlineAttrsAndGroupsFrom: s.
			blocks := Dictionary new.
			blocks at: 'entry' put: OrderedCollection new.
			fn := IdentityDictionary new
				      at: #name put: name;
				      at: #header put: s;
				      at: #cc put: (cls extractCcFromHeader: s);
				      at: #attrs put: ag first;
				      at: #attrGroups put: ag second;
				      at: #blockOrder put: (OrderedCollection with: 'entry');
				      at: #blocks put: blocks;
				      at: #lineNo put: lineno;
				      yourself.
			(funcs includesKey: name) ifFalse: [ funcOrder add: name ].
			funcs at: name put: fn.
			^ { fn. nil } ].
		^ #( nil nil ) ].
	(s beginsWith: '@') ifTrue: [
		(cls parseGlobalStartNameIn: s) ifNotNil: [ :gname |
			| noStr depth |
			noStr := cls stripQuotedStrings: s.
			depth := (cls countChar: $[ in: noStr) - (cls countChar: $] in: noStr).
			depth > 0
				ifTrue: [
					^ {
						  nil.
						  {
							  gname.
							  lineno.
							  (OrderedCollection with: s).
							  depth } } ]
				ifFalse: [ globalsRaw at: gname put: { lineno. s } ] ] ].
	^ #( nil nil )
]

{ #category : 'private' }
LLVMIRVerifier >> accumulateGlobal: curGlobal withLine: s [

	| gname gline glines depth noStr |
	gname := curGlobal first.
	gline := curGlobal second.
	glines := curGlobal third.
	depth := curGlobal fourth.
	glines add: s.
	noStr := self class stripQuotedStrings: s.
	depth := depth + (self class countChar: $[ in: noStr)
	         - (self class countChar: $] in: noStr).
	^ depth <= 0
		  ifTrue: [
			  globalsRaw at: gname put: { gline. (String lf join: glines) }.
			  nil ]
		  ifFalse: [ { gname. gline. glines. depth } ]
]

{ #category : 'private' }
LLVMIRVerifier >> recordNounwindLineIfInstruction: cleanLine lineNo: lineno [

	| noStr s |
	noStr := self class stripQuotedStrings: cleanLine.
	(self class containsWord: 'nounwind' in: noStr) ifFalse: [ ^ self ].
	s := noStr trimBoth.
	((s beginsWith: 'define ') or: [
		 (s beginsWith: 'declare ') or: [ s beginsWith: 'attributes ' ] ])
		ifTrue: [ ^ self ].
	nounwindInstLines add: {
			lineno.
			(s copyFrom: 1 to: (100 min: s size)) }
]

{ #category : 'accessing' }
LLVMIRVerifier >> triple [

	^ triple
]
