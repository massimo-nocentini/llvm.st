"
Pass 1 Native (`pass1-native`), Pass 1 WebAssembly (`pass1-wasm`), and Pass 2
Copy-and-Patch Stencils (`pass2-stencils`, `.ll` + `stencils_<arch>.h` +
`jit_pass2.inc`) invariant verifiers for `LLVMIRVerifier`.
"
Class {
	#name : 'LLVMIRVerifierPass1And2',
	#superclass : 'Object',
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'private - pass2' }
LLVMIRVerifierPass1And2 class >> a64RsbAsmMatches: asmStr [
	"Match `(?:^|[^a-zA-Z_])blr\s+`."

	| pos n hit |
	(asmStr includesSubstring: 'blr') ifFalse: [ ^ false ].
	n := asmStr size.
	pos := 1.
	[
		hit := asmStr findString: 'blr' startingAt: pos.
		hit > 0 ] whileTrue: [
		((hit = 1 or: [
			  (LLVMIRVerifier isAlphaOrUnderscore: (asmStr at: hit - 1)) not ])
			 and: [ hit + 3 <= n and: [ (asmStr at: hit + 3) isSeparator ] ])
			ifTrue: [ ^ true ].
		pos := hit + 1 ].
	^ false
]

{ #category : 'private - pass1' }
LLVMIRVerifierPass1And2 class >> checkHybridJitOutEntryOn: mod arch: arch errors: errors [

	| hasJitPass1 e0Fn modAsm expectedAsmClear |
	hasJitPass1 := (mod funcs includesKey: 'llvmir_jit_thunk_compile')
		               or: [
		               mod funcs includesKey: 'llvmir_jit_thunk_compile_impl' ].
	hasJitPass1 ifFalse: [ ^ self ].

	"1. Every required JIT thunk must exist and access st->jitOutEntry"
	self requiredJitOutEntryThunks do: [ :baseName |
		| tfn |
		tfn := mod funcs
			       at: baseName , '_impl'
			       ifAbsent: [ mod funcs at: baseName ifAbsent: [ nil ] ].
		tfn
			ifNil: [
				errors add:
					'Pass 1 (--jit) missing required thunk `@' , baseName , '`' ]
			ifNotNil: [
				| hasGep |
				hasGep := (tfn at: #blockOrder) anySatisfy: [ :b |
					          ((tfn at: #blocks) at: b) anySatisfy: [ :pair |
						          (self matchJitOutEntryGepIn: pair second) notNil ] ].
				hasGep ifFalse: [
					errors add:
						'L' , (tfn at: #lineNo) printString , ' (@'
						, (tfn at: #name)
						, '): missing `st->jitOutEntry` (offset ' , LLVMHotStateOffsets offJitOutent printString , ') access/clear' ] ] ].

	"2. Across ALL Pass 1 functions, every GEP to st->jitOutEntry that is loaded must also be cleared to null"
	mod funcOrder do: [ :fname |
		| fn jePtrs jeLoaded jeCleared uncleared |
		fn := mod funcs at: fname.
		jePtrs := Set new.
		jeLoaded := Set new.
		jeCleared := Set new.
		(fn at: #blockOrder) do: [ :b |
			((fn at: #blocks) at: b) do: [ :pair |
				| ins gepVar ldPtr clrPtr |
				ins := pair second.
				gepVar := self matchJitOutEntryGepIn: ins.
				gepVar
					ifNotNil: [ jePtrs add: gepVar ]
					ifNil: [
						ldPtr := self matchLoadPtrFromIn: ins.
						(ldPtr notNil and: [ jePtrs includes: ldPtr ])
							ifTrue: [ jeLoaded add: ldPtr ]
							ifFalse: [
								clrPtr := self matchStorePtrNullToIn: ins.
								(clrPtr notNil and: [ jePtrs includes: clrPtr ]) ifTrue: [
									jeCleared add: clrPtr ] ] ] ] ].
		uncleared := (jeLoaded difference: jeCleared) asArray sorted.
		uncleared ifNotEmpty: [
			errors add:
				'L' , (fn at: #lineNo) printString , ' (@' , fname
				, '): loads st->jitOutEntry (offset ' , LLVMHotStateOffsets offJitOutent printString , ') via '
				, (', ' join: uncleared)
				, ' without clearing `store ptr null`' ] ].

	"3. Hybrid JIT+AOT: @llvmir_aot_exec_e0(_impl) entry block must clear st->jitOutEntry before calling %aot_fn"
	e0Fn := mod funcs
		        at: 'llvmir_aot_exec_e0_impl'
		        ifAbsent: [
		        mod funcs at: 'llvmir_aot_exec_e0' ifAbsent: [ nil ] ].
	e0Fn ifNotNil: [
		| entryInsns e0Ptrs clearedBeforeCall stop |
		entryInsns := (e0Fn at: #blocks) at: 'entry' ifAbsent: [ #(  ) ].
		e0Ptrs := Set new.
		clearedBeforeCall := false.
		stop := false.
		entryInsns do: [ :pair |
			stop ifFalse: [
				| ins |
				ins := pair second.
				(ins includesSubstring: '%aot_fn(')
					ifTrue: [ stop := true ]
					ifFalse: [
						(self matchJitOutEntryGepIn: ins)
							ifNotNil: [ :gv | e0Ptrs add: gv ]
							ifNil: [
								(self matchStorePtrNullToIn: ins) ifNotNil: [ :cp |
									(e0Ptrs includes: cp) ifTrue: [
										clearedBeforeCall := true ] ] ] ] ] ].
		clearedBeforeCall ifFalse: [
			errors add:
				'L' , (e0Fn at: #lineNo) printString , ' (@'
				, (e0Fn at: #name)
				, '): entry block must clear st->jitOutEntry (offset ' , LLVMHotStateOffsets offJitOutent printString , ') to null before calling %aot_fn' ] ].

	"4. Mode-5 PIC-miss inline-asm wrapper must clear st->jitOutEntry"
	modAsm := String lf join: mod moduleAsmLines.
	expectedAsmClear := arch = 'x86_64'
		                    ifTrue: [ 'movq $0, ' , LLVMHotStateOffsets offJitOutent printString , '(%r13)' ]
		                    ifFalse: [ 'str xzr, [x20, #' , LLVMHotStateOffsets offJitOutent printString , ']' ].
	(modAsm includesSubstring: expectedAsmClear) ifFalse: [
		errors add:
			'Pass 1 (--jit, ' , arch
			, ') module asm missing mode-5 st->jitOutEntry clear `'
			, expectedAsmClear , '`' ]
]

{ #category : 'private - pass1' }
LLVMIRVerifierPass1And2 class >> checkPrepareInterpFileIfPresentForCanonical: canonicalPathOrNil errors: errors repoRoot: repoRootOrNil warningStream: warnStream [

	| effRepoRoot candidates envLlvmSt foundRef canonRef |
	(canonicalPathOrNil isNil or: [ canonicalPathOrNil isEmpty ]) ifTrue: [
		^ self ].
	effRepoRoot := self
		               resolveRepoRoot: repoRootOrNil
		               forCanonicalPath: canonicalPathOrNil.
	candidates := OrderedCollection new.
	envLlvmSt := OSEnvironment current
		             at: 'LLVMIR_LLVM_ST_DIR'
		             ifAbsent: [ '' ].
	envLlvmSt isEmpty ifFalse: [
		candidates add:
			envLlvmSt asFileReference / 'src' / 'LLVM-VMBackend'
			/ 'LLVMInterpPreparer.class.st' ].
	candidates add:
		effRepoRoot / 'plugins' / 'LLVMOrcPlugin' / 'llvm.st' / 'src'
		/ 'LLVM-VMBackend' / 'LLVMInterpPreparer.class.st'.
	candidates add:
		effRepoRoot parent / 'llvm.st' / 'src' / 'LLVM-VMBackend'
		/ 'LLVMInterpPreparer.class.st'.

	foundRef := candidates detect: [ :ref | ref exists and: [ ref isFile ] ] ifNone: [ nil ].
	foundRef
		ifNotNil: [
			| prepText |
			prepText := foundRef
				            readStreamEncoded: 'utf8'
				            do: [ :rs | rs contents ].
			self verifyPrepareInterpExta: prepText errors: errors ]
		ifNil: [
			warnStream ifNotNil: [
				warnStream
					nextPutAll:
						'verify_ir WARNING: LLVMInterpPreparer.class.st not found in '
						, (', ' join: (candidates collect: #pathString))
						, '; skipping extA preparer source check';
					lf ] ].

	canonRef := canonicalPathOrNil asFileReference.
	(canonRef exists and: [ canonRef isFile ]) ifTrue: [
		| canonTxt |
		canonTxt := canonRef
			            readStreamEncoded: 'utf8'
			            do: [ :rs | rs contents ].
		(canonTxt includesSubstring: '@bc_push_full_closure(') ifFalse: [
			errors add:
				'Canonical IR ''' , canonicalPathOrNil
				, ''' is missing `@bc_push_full_closure` definition' ] ]
]

{ #category : 'private - pass2' }
LLVMIRVerifierPass1And2 class >> extractAsmStringsIn: ins [
	"Match `\basm\b(?:\s+sideeffect)?\s+""([^""]*)""\s*,\s*""([^""]*)""`.
	 Answer `{ asmStr . constraintsStr }` or nil."

	| pos n hit |
	(ins includesSubstring: 'asm') ifFalse: [ ^ nil ].
	n := ins size.
	pos := 1.
	[
		hit := ins findString: 'asm' startingAt: pos.
		hit > 0 ] whileTrue: [
		((hit = 1 or: [ (LLVMIRVerifier isWordChar: (ins at: hit - 1)) not ])
			 and: [ hit + 3 <= n and: [ (ins at: hit + 3) isSeparator ] ])
			ifTrue: [
				| p q1End q2Start q2End |
				p := LLVMIRVerifier skipSeparatorsIn: ins startingAt: hit + 3.
				((ins copyFrom: p to: ((p + 9) min: n)) = 'sideeffect' and: [
					 p + 10 <= n and: [ (ins at: p + 10) isSeparator ] ])
					ifTrue: [
						p := LLVMIRVerifier
							     skipSeparatorsIn: ins
							     startingAt: p + 10 ].
				(p <= n and: [ (ins at: p) == $" ]) ifTrue: [
					q1End := ins indexOf: $" startingAt: p + 1.
					q1End > 0 ifTrue: [
						q2Start := LLVMIRVerifier
							           skipSeparatorsIn: ins
							           startingAt: q1End + 1.
						(q2Start <= n and: [ (ins at: q2Start) == $, ]) ifTrue: [
							q2Start := LLVMIRVerifier
								           skipSeparatorsIn: ins
								           startingAt: q2Start + 1.
							(q2Start <= n and: [ (ins at: q2Start) == $" ]) ifTrue: [
								q2End := ins indexOf: $" startingAt: q2Start + 1.
								q2End > 0 ifTrue: [
									^ {
										  (ins copyFrom: p + 1 to: q1End - 1).
										  (ins copyFrom: q2Start + 1 to: q2End - 1) } ] ] ] ] ] ].
		pos := hit + 1 ].
	^ nil
]

{ #category : 'private - pass2' }
LLVMIRVerifierPass1And2 class >> extractCFuncBodyNamed: fnName in: cCode [
	"Extract brace-delimited C function body for `fnName` from comment-stripped C code."

	| pos n hit |
	n := cCode size.
	pos := 1.
	[
		hit := cCode findString: fnName startingAt: pos.
		hit > 0 ] whileTrue: [
		| endFn |
		endFn := hit + fnName size - 1.
		((hit = 1 or: [ (LLVMIRVerifier isWordChar: (cCode at: hit - 1)) not ])
			 and: [
				 endFn < n and: [
					 (LLVMIRVerifier isWordChar: (cCode at: endFn + 1)) not ] ])
			ifTrue: [
				| p rparen ok |
				p := LLVMIRVerifier skipSeparatorsIn: cCode startingAt: endFn + 1.
				(p <= n and: [ (cCode at: p) == $( ]) ifTrue: [
					rparen := p + 1.
					ok := true.
					[ rparen <= n and: [ ok and: [ (cCode at: rparen) ~~ $) ] ] ]
						whileTrue: [
							| ch |
							ch := cCode at: rparen.
							(ch == $; or: [ ch == ${ or: [ ch == $} ] ]) ifTrue: [
								ok := false ].
							rparen := rparen + 1 ].
					(ok and: [ rparen <= n and: [ (cCode at: rparen) == $) ] ])
						ifTrue: [
							p := LLVMIRVerifier
								     skipSeparatorsIn: cCode
								     startingAt: rparen + 1.
							(p <= n and: [ (cCode at: p) == ${ ]) ifTrue: [
								^ self scanBalancedBracesIn: cCode startingAt: p ] ] ] ].
		pos := hit + 1 ].
	^ nil
]

{ #category : 'private - pass1' }
LLVMIRVerifierPass1And2 class >> findCallTargetIn: rest [
	"Match `([@%][A-Za-z0-9_.$]+)\s*\(`. Answer `{ target . prefixBeforeTarget }` or `{ '' . rest }`."

	| i n |
	n := rest size.
	i := 1.
	[ i <= n ] whileTrue: [
		| ch |
		ch := rest at: i.
		(ch == $@ or: [ ch == $% ]) ifTrue: [
			| idPair |
			idPair := LLVMIRVerifier extractIrIdentFrom: rest startingAt: i + 1.
			idPair ifNotNil: [
				| afterId |
				afterId := LLVMIRVerifier
					           skipSeparatorsIn: rest
					           startingAt: idPair second.
				(afterId <= n and: [ (rest at: afterId) == $( ]) ifTrue: [
					^ {
						  ((String with: ch) , idPair first).
						  (rest copyFrom: 1 to: i - 1) } ] ] ].
		i := i + 1 ].
	^ { ''. rest }
]

{ #category : 'private - pass2' }
LLVMIRVerifierPass1And2 class >> findHoleCaseOrEqFor: holeName in: jitCode [
	"Match `(?:\bcase\s+<hole>\s*:|==\s*<hole>\b)` in comment-stripped jit_pass2.inc."

	| pos n hit |
	(jitCode includesSubstring: holeName) ifFalse: [ ^ false ].
	n := jitCode size.
	"1. Check `case <hole>:`"
	pos := 1.
	[
		hit := jitCode findString: 'case' startingAt: pos.
		hit > 0 ] whileTrue: [
		((hit = 1 or: [ (LLVMIRVerifier isWordChar: (jitCode at: hit - 1)) not ])
			 and: [ hit + 4 <= n and: [ (jitCode at: hit + 4) isSeparator ] ])
			ifTrue: [
				| p endHole |
				p := LLVMIRVerifier skipSeparatorsIn: jitCode startingAt: hit + 4.
				endHole := p + holeName size - 1.
				(endHole <= n and: [
					 (jitCode copyFrom: p to: endHole) = holeName ]) ifTrue: [
					p := LLVMIRVerifier
						     skipSeparatorsIn: jitCode
						     startingAt: endHole + 1.
					(p <= n and: [ (jitCode at: p) == $: ]) ifTrue: [ ^ true ] ] ].
		pos := hit + 1 ].
	"2. Check `== <hole>\b`"
	pos := 1.
	[
		hit := jitCode findString: '==' startingAt: pos.
		hit > 0 ] whileTrue: [
		| p endHole |
		p := LLVMIRVerifier skipSeparatorsIn: jitCode startingAt: hit + 2.
		endHole := p + holeName size - 1.
		(endHole <= n and: [
			 (jitCode copyFrom: p to: endHole) = holeName and: [
				 endHole = n or: [
					 (LLVMIRVerifier isWordChar: (jitCode at: endHole + 1)) not ] ] ])
			ifTrue: [ ^ true ].
		pos := hit + 2 ].
	^ false
]

{ #category : 'private - pass2' }
LLVMIRVerifierPass1And2 class >> findJitOutEntryAssignmentsIn: body [
	"Scan `st -> jitOutEntry = ...` assignments in `body`.
	 Answer `{ firstClearIndexOrZero . firstNonNullSetIndexOrZero }`."

	| firstClear firstSet pos n hit |
	firstClear := 0.
	firstSet := 0.
	n := body size.
	pos := 1.
	[
		hit := body findString: 'st' startingAt: pos.
		hit > 0 ] whileTrue: [
		(hit = 1 or: [ (LLVMIRVerifier isWordChar: (body at: hit - 1)) not ])
			ifTrue: [
				| p |
				p := LLVMIRVerifier skipSeparatorsIn: body startingAt: hit + 2.
				(p + 1 <= n and: [
					 (body at: p) == $- and: [ (body at: p + 1) == $> ] ]) ifTrue: [
					p := LLVMIRVerifier skipSeparatorsIn: body startingAt: p + 2.
					((body copyFrom: p to: ((p + 10) min: n)) = 'jitOutEntry'
						 and: [
							 p + 11 > n or: [
								 (LLVMIRVerifier isWordChar: (body at: p + 11)) not ] ])
						ifTrue: [
							p := LLVMIRVerifier
								     skipSeparatorsIn: body
								     startingAt: p + 11.
							(p <= n and: [
								 (body at: p) == $= and: [
									 p = n or: [ (body at: p + 1) ~~ $= ] ] ]) ifTrue: [
								| rhsStart isNullClear |
								rhsStart := LLVMIRVerifier
									            skipSeparatorsIn: body
									            startingAt: p + 1.
								isNullClear := false.
								((body
									  copyFrom: rhsStart
									  to: ((rhsStart + 3) min: n)) = 'NULL' and: [
									 | afterNull |
									 afterNull := LLVMIRVerifier
										              skipSeparatorsIn: body
										              startingAt: rhsStart + 4.
									 afterNull <= n and: [ (body at: afterNull) == $; ] ])
									ifTrue: [ isNullClear := true ].
								(rhsStart <= n and: [ (body at: rhsStart) == $0 ]) ifTrue: [
									| afterZero |
									afterZero := LLVMIRVerifier
										             skipSeparatorsIn: body
										             startingAt: rhsStart + 1.
									(afterZero <= n and: [ (body at: afterZero) == $; ])
										ifTrue: [ isNullClear := true ] ].
								isNullClear
									ifTrue: [
										firstClear = 0 ifTrue: [ firstClear := hit ] ]
									ifFalse: [
										firstSet = 0 ifTrue: [ firstSet := hit ] ] ] ] ] ].
		pos := hit + 1 ].
	^ { firstClear. firstSet }
]

{ #category : 'private - pass2' }
LLVMIRVerifierPass1And2 class >> findTokenPosition: tok inCBody: body [

	| pos n hit |
	tok = 'return' ifFalse: [ ^ body findString: tok startingAt: 1 ].
	n := body size.
	pos := 1.
	[
		hit := body findString: 'return' startingAt: pos.
		hit > 0 ] whileTrue: [
		((hit = 1 or: [ (LLVMIRVerifier isWordChar: (body at: hit - 1)) not ])
			 and: [
				 hit + 5 = n or: [
					 (LLVMIRVerifier isWordChar: (body at: hit + 6)) not ] ])
			ifTrue: [ ^ hit ].
		pos := hit + 1 ].
	^ 0
]

{ #category : 'private - pass1' }
LLVMIRVerifierPass1And2 class >> hasExtABytecodeCase225GuardIn: active [
	"Match `(?:\(|#\(\s*)\s*[""']extABytecode[""']\s*,?\s*[""']case 225:[""']\s*\)`."

	| pos n hit |
	(active includesSubstring: 'extABytecode') ifFalse: [ ^ false ].
	n := active size.
	pos := 1.
	[
		hit := active findString: 'extABytecode' startingAt: pos.
		hit > 0 ] whileTrue: [
		| q1Idx q1 end1 |
		q1Idx := hit - 1.
		end1 := hit + 12.
		(q1Idx >= 2 and: [
			 end1 <= n and: [
				 q1 := active at: q1Idx.
				 (q1 == $" or: [ q1 == $' ]) and: [ (active at: end1) == q1 ] ] ])
			ifTrue: [
				| b p q2 |
				b := q1Idx - 1.
				[ b >= 1 and: [ (active at: b) isSeparator ] ] whileTrue: [
					b := b - 1 ].
				(b >= 1 and: [ (active at: b) == $( ]) ifTrue: [
					p := LLVMIRVerifier
						     skipSeparatorsIn: active
						     startingAt: end1 + 1.
					(p <= n and: [ (active at: p) == $, ]) ifTrue: [
						p := LLVMIRVerifier
							     skipSeparatorsIn: active
							     startingAt: p + 1 ].
					(p <= n and: [
						 q2 := active at: p.
						 q2 == $" or: [ q2 == $' ] ]) ifTrue: [
						((active copyFrom: p + 1 to: ((p + 9) min: n)) = 'case 225:'
							 and: [ p + 10 <= n and: [ (active at: p + 10) == q2 ] ])
							ifTrue: [
								p := LLVMIRVerifier
									     skipSeparatorsIn: active
									     startingAt: p + 11.
								(p <= n and: [ (active at: p) == $) ]) ifTrue: [
									^ true ] ] ] ] ].
		pos := hit + 1 ].
	^ false
]

{ #category : 'private - pass2' }
LLVMIRVerifierPass1And2 class >> isColdStencilName: name [

	^ (name includesSubstring: '_cold')
		  or: [
			  (name includesSubstring: '_slow_') or: [
				  name beginsWith: 'stencil_jit_cold_fallback_' ] ]
]

{ #category : 'private - pass1' }
LLVMIRVerifierPass1And2 class >> isAllocaInsn: ins [
	"Match `^%[A-Za-z0-9_.$]+\s*=\s*alloca\b`."

	| assign rhs |
	(ins includesSubstring: 'alloca') ifFalse: [ ^ false ].
	assign := LLVMIRVerifier parseLhsAssignIn: ins.
	assign ifNil: [ ^ false ].
	rhs := assign second.
	^ (rhs beginsWith: 'alloca') and: [
		  rhs size = 6 or: [ (LLVMIRVerifier isWordChar: (rhs at: 7)) not ] ]
]

{ #category : 'private - pass1' }
LLVMIRVerifierPass1And2 class >> matchCallInsn: ins [
	"Match `^(?:(%[A-Za-z0-9_.$]+)\s*=\s*)?(musttail\s+|tail\s+|notail\s+)?call\b(.*)$`.
	 Answer `{ resVarOrNil . tailKwString . restString }` or nil."

	| assign resVar rhs tailKw |
	(ins includesSubstring: 'call') ifFalse: [ ^ nil ].
	assign := LLVMIRVerifier parseLhsAssignIn: ins.
	resVar := assign ifNotNil: [ assign first ].
	rhs := assign
		       ifNotNil: [ assign second ]
		       ifNil: [ ins ].
	tailKw := ''.
	#( 'musttail' 'tail' 'notail' ) do: [ :kw |
		(tailKw isEmpty and: [
			 (rhs beginsWith: kw) and: [
				 rhs size > kw size and: [ (rhs at: kw size + 1) isSeparator ] ] ])
			ifTrue: [
				| nextIdx |
				tailKw := kw.
				nextIdx := LLVMIRVerifier
					           skipSeparatorsIn: rhs
					           startingAt: kw size + 1.
				rhs := rhs copyFrom: nextIdx to: rhs size ] ].
	((rhs beginsWith: 'call') and: [
		 rhs size = 4 or: [ (LLVMIRVerifier isWordChar: (rhs at: 5)) not ] ])
		ifFalse: [ ^ nil ].
	^ {
		  resVar.
		  tailKw.
		  (rhs copyFrom: 5 to: rhs size) }
]

{ #category : 'private - pass1' }
LLVMIRVerifierPass1And2 class >> matchJitOutEntryGepIn: ins [
	"Match `^(%[A-Za-z0-9_.$]+)\s*=\s*getelementptr\s+inbounds\s+i8,\s*ptr\s+%vm,\s*i64\s+<offJitOutent>\b`.
	 Answer lhs `%var` or nil."

	| offset assign rhs toks |
	offset := LLVMHotStateOffsets offJitOutent printString.
	(ins includesSubstring: offset) ifFalse: [ ^ nil ].
	(ins includesSubstring: 'getelementptr') ifFalse: [ ^ nil ].
	assign := LLVMIRVerifier parseLhsAssignIn: ins.
	assign ifNil: [ ^ nil ].
	rhs := assign second.
	toks := rhs substrings.
	(toks size >= 7 and: [
		 (toks at: 1) = 'getelementptr' and: [
			 (toks at: 2) = 'inbounds' and: [
				 (toks at: 3) = 'i8,' and: [
					 (toks at: 4) = 'ptr' and: [
						 (toks at: 5) = '%vm,' and: [
							 (toks at: 6) = 'i64' and: [
								 (toks at: 7) = offset or: [
									 (toks at: 7) beginsWith: offset , ',' ] ] ] ] ] ] ] ])
		ifFalse: [ ^ nil ].
	^ assign first
]

{ #category : 'private - pass1' }
LLVMIRVerifierPass1And2 class >> matchLoadPtrFromIn: ins [
	"Match `^%[A-Za-z0-9_.$]+\s*=\s*load\s+ptr,\s*ptr\s+(%[A-Za-z0-9_.$]+)\b`. Answer source ptr `%var` or nil."

	| assign rhs p varPair |
	(ins includesSubstring: 'load') ifFalse: [ ^ nil ].
	assign := LLVMIRVerifier parseLhsAssignIn: ins.
	assign ifNil: [ ^ nil ].
	rhs := assign second.
	((rhs beginsWith: 'load') and: [
		 rhs size > 4 and: [ (rhs at: 5) isSeparator ] ]) ifFalse: [ ^ nil ].
	p := LLVMIRVerifier skipSeparatorsIn: rhs startingAt: 5.
	((rhs copyFrom: p to: ((p + 3) min: rhs size)) = 'ptr,') ifFalse: [
		^ nil ].
	p := LLVMIRVerifier skipSeparatorsIn: rhs startingAt: p + 4.
	((rhs copyFrom: p to: ((p + 2) min: rhs size)) = 'ptr' and: [
		 p + 3 <= rhs size and: [ (rhs at: p + 3) isSeparator ] ])
		ifFalse: [ ^ nil ].
	p := LLVMIRVerifier skipSeparatorsIn: rhs startingAt: p + 3.
	varPair := LLVMIRVerifier extractIrVarFrom: rhs startingAt: p.
	^ varPair ifNotNil: [ varPair first ]
]

{ #category : 'private - pass1' }
LLVMIRVerifierPass1And2 class >> matchRetValIn: ins [
	"Match `^ret\s+\S+\s+(%[A-Za-z0-9_.$]+)$`. Answer returned `%var` or nil."

	| p tyEnd varPair |
	((ins beginsWith: 'ret') and: [
		 ins size > 3 and: [ (ins at: 4) isSeparator ] ]) ifFalse: [ ^ nil ].
	p := LLVMIRVerifier skipSeparatorsIn: ins startingAt: 4.
	tyEnd := p.
	[ tyEnd <= ins size and: [ (ins at: tyEnd) isSeparator not ] ]
		whileTrue: [ tyEnd := tyEnd + 1 ].
	tyEnd > p ifFalse: [ ^ nil ].
	p := LLVMIRVerifier skipSeparatorsIn: ins startingAt: tyEnd.
	varPair := LLVMIRVerifier extractIrVarFrom: ins startingAt: p.
	(varPair notNil and: [ varPair second = (ins size + 1) ]) ifFalse: [
		^ nil ].
	^ varPair first
]

{ #category : 'private - pass1' }
LLVMIRVerifierPass1And2 class >> matchStorePtrNullToIn: ins [
	"Match `^store\s+ptr\s+null,\s*ptr\s+(%[A-Za-z0-9_.$]+)\b`. Answer destination ptr `%var` or nil."

	| p varPair |
	((ins beginsWith: 'store') and: [
		 ins includesSubstring: 'null,' ]) ifFalse: [ ^ nil ].
	(ins size > 5 and: [ (ins at: 6) isSeparator ]) ifFalse: [ ^ nil ].
	p := LLVMIRVerifier skipSeparatorsIn: ins startingAt: 6.
	((ins copyFrom: p to: ((p + 2) min: ins size)) = 'ptr' and: [
		 p + 3 <= ins size and: [ (ins at: p + 3) isSeparator ] ])
		ifFalse: [ ^ nil ].
	p := LLVMIRVerifier skipSeparatorsIn: ins startingAt: p + 3.
	((ins copyFrom: p to: ((p + 4) min: ins size)) = 'null,') ifFalse: [
		^ nil ].
	p := LLVMIRVerifier skipSeparatorsIn: ins startingAt: p + 5.
	((ins copyFrom: p to: ((p + 2) min: ins size)) = 'ptr' and: [
		 p + 3 <= ins size and: [ (ins at: p + 3) isSeparator ] ])
		ifFalse: [ ^ nil ].
	p := LLVMIRVerifier skipSeparatorsIn: ins startingAt: p + 3.
	varPair := LLVMIRVerifier extractIrVarFrom: ins startingAt: p.
	^ varPair ifNotNil: [ varPair first ]
]

{ #category : 'private - pass1' }
LLVMIRVerifierPass1And2 class >> matchSwitchCaseIn: ins [
	"Match `^i32\s+(\d+),\s*label\s+%([A-Za-z0-9_.$]+)$`. Answer `{ cidInt . labelName }` or nil."

	| p dStart cid idPair |
	((ins beginsWith: 'i32') and: [
		 ins size > 3 and: [ (ins at: 4) isSeparator ] ]) ifFalse: [ ^ nil ].
	p := LLVMIRVerifier skipSeparatorsIn: ins startingAt: 4.
	dStart := p.
	[ p <= ins size and: [ (ins at: p) isDigit ] ] whileTrue: [ p := p + 1 ].
	(p > dStart and: [ p <= ins size and: [ (ins at: p) == $, ] ])
		ifFalse: [ ^ nil ].
	cid := (ins copyFrom: dStart to: p - 1) asInteger.
	p := LLVMIRVerifier skipSeparatorsIn: ins startingAt: p + 1.
	((ins copyFrom: p to: ((p + 4) min: ins size)) = 'label' and: [
		 p + 5 <= ins size and: [ (ins at: p + 5) isSeparator ] ])
		ifFalse: [ ^ nil ].
	p := LLVMIRVerifier skipSeparatorsIn: ins startingAt: p + 5.
	(p < ins size and: [ (ins at: p) == $% ]) ifFalse: [ ^ nil ].
	idPair := LLVMIRVerifier extractIrIdentFrom: ins startingAt: p + 1.
	(idPair notNil and: [ idPair second = (ins size + 1) ]) ifFalse: [
		^ nil ].
	^ { cid. idPair first }
]

{ #category : 'private - pass1' }
LLVMIRVerifierPass1And2 class >> matchSwitchStartIn: ins [
	"Match `^switch\s+i32\s+%[A-Za-z0-9_.$]+,\s*label\s+%([A-Za-z0-9_.$]+)\s*\[`.
	 Answer defaultLabelName or nil."

	| p varPair lblPair |
	((ins beginsWith: 'switch') and: [
		 ins size > 6 and: [ (ins at: 7) isSeparator ] ]) ifFalse: [ ^ nil ].
	p := LLVMIRVerifier skipSeparatorsIn: ins startingAt: 7.
	((ins copyFrom: p to: ((p + 2) min: ins size)) = 'i32' and: [
		 p + 3 <= ins size and: [ (ins at: p + 3) isSeparator ] ])
		ifFalse: [ ^ nil ].
	p := LLVMIRVerifier skipSeparatorsIn: ins startingAt: p + 3.
	varPair := LLVMIRVerifier extractIrVarFrom: ins startingAt: p.
	varPair ifNil: [ ^ nil ].
	p := varPair second.
	(p <= ins size and: [ (ins at: p) == $, ]) ifFalse: [ ^ nil ].
	p := LLVMIRVerifier skipSeparatorsIn: ins startingAt: p + 1.
	((ins copyFrom: p to: ((p + 4) min: ins size)) = 'label' and: [
		 p + 5 <= ins size and: [ (ins at: p + 5) isSeparator ] ])
		ifFalse: [ ^ nil ].
	p := LLVMIRVerifier skipSeparatorsIn: ins startingAt: p + 5.
	(p < ins size and: [ (ins at: p) == $% ]) ifFalse: [ ^ nil ].
	lblPair := LLVMIRVerifier extractIrIdentFrom: ins startingAt: p + 1.
	lblPair ifNil: [ ^ nil ].
	p := LLVMIRVerifier skipSeparatorsIn: ins startingAt: lblPair second.
	(p <= ins size and: [ (ins at: p) == $[ ]) ifFalse: [ ^ nil ].
	^ lblPair first
]

{ #category : 'private - pass2' }
LLVMIRVerifierPass1And2 class >> parseCIntegerLiteral: rawToken [

	| s |
	s := rawToken trimBoth.
	[ s isNotEmpty and: [ s last == $U or: [ s last == $u ] ] ]
		whileTrue: [ s := s copyFrom: 1 to: s size - 1 ].
	((s beginsWith: '0x') or: [ s beginsWith: '0X' ]) ifTrue: [
		^ Integer readFrom: (s copyFrom: 3 to: s size) asUppercase base: 16 ].
	^ s asInteger
]

{ #category : 'private - pass2' }
LLVMIRVerifierPass1And2 class >> parseStencilDescriptorsIn: hdrText enumValues: enumVals errors: errors [
	"Match `{ ""(stencil_[a-z0-9_]+)"" , llvmir_[a-z0-9_]+_code , (\d+) , (\d+) , ([A-Za-z0-9_]+) , (0x...|...) , (ST_...|0x...|...) }`."

	| descs pos n hit |
	descs := OrderedCollection new.
	n := hdrText size.
	pos := 1.
	[
		hit := hdrText findString: '"stencil_' startingAt: pos.
		hit > 0 ] whileTrue: [
		| b qEnd rbrace |
		b := hit - 1.
		[ b >= 1 and: [ (hdrText at: b) isSeparator ] ] whileTrue: [
			b := b - 1 ].
		qEnd := hdrText indexOf: $" startingAt: hit + 1.
		(b >= 1 and: [ (hdrText at: b) == ${ and: [ qEnd > 0 ] ]) ifTrue: [
			rbrace := hdrText indexOf: $} startingAt: qEnd + 1.
			rbrace > 0 ifTrue: [
				| stName rest parts |
				stName := hdrText copyFrom: hit + 1 to: qEnd - 1.
				rest := hdrText copyFrom: qEnd + 1 to: rbrace - 1.
				parts := (rest splitOn: $,) collect: #trimBoth.
				"parts at: 1 is empty before first comma; 2=code, 3=size, 4=num_relocs, 5=rptr, 6=jcc, 7=comp"
				(parts size = 7 and: [
					 ((parts at: 2) beginsWith: 'llvmir_') and: [
						 ((parts at: 2) endsWith: '_code') and: [
							 ((parts at: 3) allSatisfy: #isDigit) and: [
								 (parts at: 4) allSatisfy: #isDigit ] ] ] ])
					ifTrue: [
						| compRaw compIdx |
						compRaw := parts at: 7.
						(compRaw beginsWith: 'ST_')
							ifTrue: [
								(enumVals includesKey: compRaw)
									ifTrue: [ compIdx := enumVals at: compRaw ]
									ifFalse: [
										errors add:
											'Stencil ''' , stName
											, ''' references unknown cold_companion enum '''
											, compRaw , ''''.
										compIdx := 16rFFFF ] ]
							ifFalse: [
								compIdx := self parseCIntegerLiteral: compRaw ].
						descs add: {
								stName.
								(parts at: 3) asInteger.
								(parts at: 4) asInteger.
								(parts at: 5).
								compIdx } ] ] ].
		pos := hit + 8 ].
	^ descs
]

{ #category : 'private - pass2' }
LLVMIRVerifierPass1And2 class >> parseStencilEnumsIn: hdrText [
	"Match `^\s*(ST_[A-Z0-9_]+)\s*=\s*(\d+)\s*,?\s*$`."

	| enumVals |
	enumVals := Dictionary new.
	hdrText linesDo: [ :line |
		| s |
		s := line trimBoth.
		(s beginsWith: 'ST_') ifTrue: [
			| eqIdx |
			eqIdx := s indexOf: $=.
			eqIdx > 0 ifTrue: [
				| sym rhs |
				sym := (s copyFrom: 1 to: eqIdx - 1) trimBoth.
				rhs := (s copyFrom: eqIdx + 1 to: s size) trimBoth.
				(rhs isNotEmpty and: [ rhs last == $, ]) ifTrue: [
					rhs := (rhs copyFrom: 1 to: rhs size - 1) trimBoth ].
				(rhs isNotEmpty and: [
					 (rhs allSatisfy: #isDigit) and: [
						 sym allSatisfy: [ :c |
							 c isUppercase or: [ c isDigit or: [ c == $_ ] ] ] ] ])
					ifTrue: [ enumVals at: sym put: rhs asInteger ] ] ] ].
	^ enumVals
]

{ #category : 'private - pass2' }
LLVMIRVerifierPass1And2 class >> parseStencilRelocArraysIn: hdrText [
	"Parse `static const LLVMIRStencilReloc llvmir_<arch>_(stencil_<name>)_relocs[] = { ... };`."

	| relocMap marker pos n hit |
	relocMap := Dictionary new.
	marker := 'LLVMIRStencilReloc'.
	n := hdrText size.
	pos := 1.
	[
		hit := hdrText findString: marker startingAt: pos.
		hit > 0 ] whileTrue: [
		| semi lbrace |
		semi := hdrText indexOf: $; startingAt: hit + marker size.
		lbrace := hdrText indexOf: ${ startingAt: hit + marker size.
		(semi > 0 and: [ lbrace > 0 and: [ lbrace < semi ] ])
			ifTrue: [
				| declHead stStart relEnd |
				declHead := (hdrText copyFrom: hit + marker size to: lbrace - 1)
					            trimBoth.
				stStart := declHead findString: '_stencil_' startingAt: 1.
				relEnd := declHead findString: '_relocs[]' startingAt: 1.
				(stStart > 0 and: [ relEnd > stStart ]) ifTrue: [
					| stName body items |
					stName := declHead copyFrom: stStart + 1 to: relEnd - 1.
					body := hdrText copyFrom: lbrace + 1 to: semi - 1.
					items := self parseStencilRelocItemsIn: body.
					relocMap at: stName put: items ].
				pos := semi + 1 ]
			ifFalse: [ pos := hit + marker size ] ].
	^ relocMap
]

{ #category : 'private - pass2' }
LLVMIRVerifierPass1And2 class >> parseStencilRelocItemsIn: body [
	"Parse `{ <off>, <RELOC_...>, <HOLE_...>, <addend> }` tuples inside a relocs array initializer."

	| items pos n lb |
	items := OrderedCollection new.
	n := body size.
	pos := 1.
	[
		lb := body indexOf: ${ startingAt: pos.
		lb > 0 ] whileTrue: [
		| rb |
		rb := body indexOf: $} startingAt: lb + 1.
		rb = 0
			ifTrue: [ pos := n + 1 ]
			ifFalse: [
				| parts |
				parts := ((body copyFrom: lb + 1 to: rb - 1) splitOn: $,)
					         collect: #trimBoth.
				(parts size = 4 and: [
					 ((parts at: 1) allSatisfy: #isDigit) and: [
						 ((parts at: 2) beginsWith: 'RELOC_') and: [
							 (parts at: 3) beginsWith: 'HOLE_' ] ] ]) ifTrue: [
					items add: {
							(parts at: 1) asInteger.
							(parts at: 2).
							(parts at: 3).
							(parts at: 4) asInteger } ].
				pos := rb + 1 ] ].
	^ items asArray
]

{ #category : 'private - pass2' }
LLVMIRVerifierPass1And2 class >> relocByteWidthMap [

	| d |
	d := Dictionary new: 24.
	d
		at: 'RELOC_X64_IMM32' put: 4;
		at: 'RELOC_X64_IMM32S' put: 4;
		at: 'RELOC_X64_PC32' put: 4;
		at: 'RELOC_X64_REL32' put: 4;
		at: 'RELOC_X64_GOT_PC32' put: 4;
		at: 'RELOC_X64_ABS64' put: 8;
		at: 'RELOC_A64_JUMP26' put: 4;
		at: 'RELOC_A64_CALL26' put: 4;
		at: 'RELOC_A64_CONDBR19' put: 4;
		at: 'RELOC_A64_TSTBR14' put: 4;
		at: 'RELOC_A64_ADR_HI21' put: 4;
		at: 'RELOC_A64_ADD_LO12' put: 4;
		at: 'RELOC_A64_LDST8_LO12' put: 4;
		at: 'RELOC_A64_LDST16_LO12' put: 4;
		at: 'RELOC_A64_LDST32_LO12' put: 4;
		at: 'RELOC_A64_LDST64_LO12' put: 4;
		at: 'RELOC_A64_LDST128_LO12' put: 4;
		at: 'RELOC_A64_GOT_PAGE' put: 4;
		at: 'RELOC_A64_GOT_LO12' put: 4;
		at: 'RELOC_A64_ABS64' put: 8.
	^ d
]

{ #category : 'private - pass1' }
LLVMIRVerifierPass1And2 class >> requiredJitOutEntryThunks [

	^ #(
		  'llvmir_jit_thunk_compile'
		  'llvmir_jit_thunk_compile_block'
		  'llvmir_jit_prim_fallback_slow_dispatch'
		  'llvmir_thunk_arith_mixed_s0'
		  'llvmir_thunk_call_prim'
	  )
]

{ #category : 'private - pass1' }
LLVMIRVerifierPass1And2 class >> resolveRepoRoot: repoRootOrNil forCanonicalPath: canonicalPath [

	| envRoot cur |
	(repoRootOrNil notNil and: [ repoRootOrNil isNotEmpty ]) ifTrue: [
		^ repoRootOrNil asFileReference ].
	envRoot := OSEnvironment current
		           at: 'LLVMIR_REPO_ROOT'
		           ifAbsent: [
			           OSEnvironment current
				           at: 'PHARO_VM_REPO_ROOT'
				           ifAbsent: [ '' ] ].
	envRoot isEmpty ifFalse: [ ^ envRoot asFileReference ].
	cur := canonicalPath asFileReference asAbsolute parent.
	1 to: 5 do: [ :step |
		(cur / 'src' / 'llvmir') isDirectory ifTrue: [ ^ cur ].
		cur parent = cur ifFalse: [ cur := cur parent ] ].
	^ FileSystem workingDirectory
]

{ #category : 'private - pass2' }
LLVMIRVerifierPass1And2 class >> scanBalancedBracesIn: cCode startingAt: openBraceIdx [

	| depth i n |
	depth := 0.
	i := openBraceIdx.
	n := cCode size.
	[ i <= n ] whileTrue: [
		| ch |
		ch := cCode at: i.
		(ch == $" or: [ ch == $' ])
			ifTrue: [
				| q inLit |
				q := ch.
				i := i + 1.
				inLit := true.
				[ i <= n and: [ inLit ] ] whileTrue: [
					(cCode at: i) == $\
						ifTrue: [ i := i + 2 ]
						ifFalse: [
							(cCode at: i) == q ifTrue: [ inLit := false ].
							i := i + 1 ] ] ]
			ifFalse: [
				ch == ${
					ifTrue: [ depth := depth + 1 ]
					ifFalse: [
						ch == $} ifTrue: [
							depth := depth - 1.
							depth = 0 ifTrue: [
								^ cCode copyFrom: openBraceIdx + 1 to: i - 1 ] ] ].
				i := i + 1 ] ].
	^ nil
]

{ #category : 'private - pass1' }
LLVMIRVerifierPass1And2 class >> verifyDispatchTableNamed: tblName tosState: tosK on: mod expectedCc: expectedCc errors: errors [

	| globalPair gline gtxt ptrBracket openList closeList body entries |
	globalPair := mod globalsRaw at: tblName ifAbsent: [ nil ].
	globalPair ifNil: [
		errors add: 'Missing dispatch table @' , tblName.
		^ self ].
	gline := globalPair first.
	gtxt := globalPair second.
	ptrBracket := gtxt findString: '256 x ptr]' startingAt: 1.
	ptrBracket = 0 ifTrue: [
		errors add: 'L' , gline printString , ': malformed dispatch table @' , tblName.
		^ self ].
	openList := gtxt indexOf: $[ startingAt: ptrBracket + 10.
	closeList := gtxt lastIndexOf: $].
	(openList = 0 or: [ closeList <= openList ]) ifTrue: [
		errors add: 'L' , gline printString , ': malformed dispatch table @' , tblName.
		^ self ].
	body := gtxt copyFrom: openList + 1 to: closeList - 1.
	entries := ((body splitOn: $,) collect: #trimBoth) reject: #isEmpty.
	entries size = 256 ifFalse: [
		errors add:
			'L' , gline printString , ': @' , tblName , ' has '
			, entries size printString , ' entries, expected exactly 256' ].

	entries withIndexDo: [ :ent :idx1 |
		| idx atIdx symPair sym |
		idx := idx1 - 1.
		(ent includesSubstring: 'null')
			ifTrue: [
				errors add:
					'L' , gline printString , ': @' , tblName , '['
					, idx printString , '] is null' ]
			ifFalse: [
				atIdx := ent indexOf: $@.
				symPair := atIdx > 0
					           ifTrue: [
						           LLVMIRVerifier
							           extractIrIdentFrom: ent
							           startingAt: atIdx + 1 ]
					           ifFalse: [ nil ].
				symPair
					ifNil: [
						errors add:
							'L' , gline printString , ': @' , tblName , '['
							, idx printString , '] has no function symbol: ' , ent ]
					ifNotNil: [
						sym := symPair first.
						(mod funcs includesKey: sym)
							ifFalse: [
								errors add:
									'L' , gline printString , ': @' , tblName , '['
									, idx printString
									, '] references undefined/declare-only @' , sym ]
							ifTrue: [
								| fnCc |
								fnCc := (mod funcs at: sym) at: #cc.
								fnCc = expectedCc ifFalse: [
									errors add:
										'L' , gline printString , ': @' , tblName , '['
										, idx printString , '] references @' , sym
										, ' with CC `' , fnCc , '`, expected `'
										, expectedCc , '`' ] ].
						(idx = 224 and: [
							 ((sym beginsWith: 'llvmir_thunk_generic_') and: [
								  sym includesSubstring: '_s' , tosK printString ]) not ])
							ifTrue: [
								errors add:
									'L' , gline printString , ': @' , tblName
									, '[224] (extA) must route to @llvmir_thunk_generic_s'
									, tosK printString
									, '* so Pass 1 never enters op 249 (bc_push_full_closure) with extA != 0, got @'
									, sym ].
						(idx = 249 and: [
							 (sym beginsWith: 'vm_h_') and: [
								 (sym includesSubstring: 'bc_push_full_closure') not ] ])
							ifTrue: [
								errors add:
									'L' , gline printString , ': @' , tblName
									, '[249] expected @vm_h_249_bc_push_full_closure_s'
									, tosK printString , ', got @' , sym ].
						(sym beginsWith: 'vm_h_')
							ifTrue: [
								| dEnd |
								(sym endsWith: '_s' , tosK printString) ifFalse: [
									errors add:
										'L' , gline printString , ': @' , tblName , '['
										, idx printString , '] handler @' , sym
										, ' has wrong TOS suffix (expected `_s'
										, tosK printString , '`)' ].
								dEnd := 6.
								[ dEnd <= sym size and: [ (sym at: dEnd) isDigit ] ]
									whileTrue: [ dEnd := dEnd + 1 ].
								(dEnd > 6 and: [
									 dEnd <= sym size and: [ (sym at: dEnd) == $_ ] ])
									ifTrue: [
										| opNum |
										opNum := (sym copyFrom: 6 to: dEnd - 1) asInteger.
										opNum = idx ifFalse: [
											errors add:
												'L' , gline printString , ': @' , tblName , '['
												, idx printString
												, '] points to wrong opcode handler @' , sym
												, ' (opcode ' , opNum printString , ')' ] ] ]
							ifFalse: [
								(sym beginsWith: 'llvmir_thunk_generic_') ifTrue: [
									(sym includesSubstring: '_s' , tosK printString)
										ifFalse: [
											errors add:
												'L' , gline printString , ': @' , tblName , '['
												, idx printString , '] generic thunk @' , sym
												, ' has wrong TOS state (expected `_s'
												, tosK printString , '`)' ] ] ] ] ] ]
]

{ #category : 'private - pass2' }
LLVMIRVerifierPass1And2 class >> verifyJitIncOutEntryClears: jitCode errors: errors [

	| entryClearFns |
	entryClearFns := {
		                 { 'llvmir_jit_try_osr'. #( 'return' ) }.
		                 { 'llvmir_jit_try_retmap_after_prim'. #( 'return' ) }.
		                 {
			                 'llvmir_rt_jit_prim_fallback'.
			                 #( 'pf(' 'interpretGeneric(' 'return' ) }.
		                 {
			                 'llvmir_rt_jit_pic_miss'.
			                 #( 'interpretGeneric(' 'llvmir_rt_call_prim(' 'return' ) } }.
	entryClearFns do: [ :spec |
		| fnName mustPrecede body |
		fnName := spec first.
		mustPrecede := spec second.
		body := self extractCFuncBodyNamed: fnName in: jitCode.
		body
			ifNil: [
				errors add:
					'jit_pass2.inc missing required function `' , fnName
					, '` for st->jitOutEntry clear guard' ]
			ifNotNil: [
				| pair clrPos setPos |
				pair := self findJitOutEntryAssignmentsIn: body.
				clrPos := pair first.
				setPos := pair second.
				clrPos = 0
					ifTrue: [
						errors add:
							'jit_pass2.inc `' , fnName
							, '` missing `st->jitOutEntry = NULL;` clear' ]
					ifFalse: [
						(setPos > 0 and: [ setPos < clrPos ]) ifTrue: [
							errors add:
								'jit_pass2.inc `' , fnName
								, '` assigns `st->jitOutEntry` before clearing `st->jitOutEntry = NULL;`' ].
						mustPrecede do: [ :tok |
							| tokPos |
							tokPos := self findTokenPosition: tok inCBody: body.
							(tokPos > 0 and: [ tokPos < clrPos ]) ifTrue: [
								errors add:
									'jit_pass2.inc `' , fnName , '` executes `' , tok
									, '` before clearing `st->jitOutEntry = NULL;`' ] ] ] ] ].

	#( 'llvmir_rt_jit_compile' 'llvmir_rt_jit_compile_block' ) do: [ :fnName |
		| body |
		body := self extractCFuncBodyNamed: fnName in: jitCode.
		body
			ifNil: [
				errors add:
					'jit_pass2.inc missing required function `' , fnName
					, '` for st->jitOutEntry clear guard' ]
			ifNotNil: [
				(self findJitOutEntryAssignmentsIn: body) first = 0 ifTrue: [
					errors add:
						'jit_pass2.inc `' , fnName
						, '` missing `st->jitOutEntry = NULL;` clear on decline path' ] ] ]
]

{ #category : 'mode 1 - pass1-native' }
LLVMIRVerifierPass1And2 class >> verifyPass1NativeOn: mod arch: arch canonicalPath: canonicalPathOrNil [

	^ self
		  verifyPass1NativeOn: mod
		  arch: arch
		  canonicalPath: canonicalPathOrNil
		  repoRoot: nil
		  warningStream: Stdio stderr
]

{ #category : 'mode 1 - pass1-native' }
LLVMIRVerifierPass1And2 class >> verifyPass1NativeOn: mod arch: arch canonicalPath: canonicalPathOrNil repoRoot: repoRootOrNil warningStream: warnStream [

	| errors stats expectedCc otherCc tripleSubs symCc vmHCount handlerCcFns musttailCalls allocaViolations |
	errors := OrderedCollection new.
	stats := Dictionary new.
	expectedCc := arch = 'x86_64'
		              ifTrue: [ 'ghccc' ]
		              ifFalse: [ 'preserve_nonecc' ].
	otherCc := arch = 'x86_64'
		           ifTrue: [ 'preserve_nonecc' ]
		           ifFalse: [ 'ghccc' ].
	tripleSubs := arch = 'x86_64'
		              ifTrue: [ #( 'x86_64' ) ]
		              ifFalse: [ #( 'aarch64' 'arm64' ) ].

	LLVMIRVerifier
		checkDatalayoutAndTripleOn: mod
		expectedSubstrings: tripleSubs
		canonicalPath: canonicalPathOrNil
		matchOnlyIfTripleMatches: true
		errors: errors;
		checkNoNoreturnOnRuntimeOn: mod errors: errors;
		checkHeartbeatIrOn: mod
		expectPresent: false
		errors: errors
		stats: stats.
	self
		checkPrepareInterpFileIfPresentForCanonical: canonicalPathOrNil
		errors: errors
		repoRoot: repoRootOrNil
		warningStream: warnStream.

	mod declOrder do: [ :name |
		| decl |
		decl := mod decls at: name.
		(#( 'setjmp' '_setjmp' 'sigsetjmp' 'longjmp' '_longjmp' 'siglongjmp' )
			 includes: name) ifTrue: [
			errors add:
				'L' , (decl at: #lineNo) printString , ': forbidden direct `'
				, name , '` declaration in Pass 1 IR' ].
		((mod
			  effectiveAttrsFor: (decl at: #attrs)
			  groups: (decl at: #attrGroups)) includes: 'returns_twice') ifTrue: [
			errors add:
				'L' , (decl at: #lineNo) printString
				, ': forbidden `returns_twice` attribute on @' , name ] ].
	mod funcOrder do: [ :name |
		| fn |
		fn := mod funcs at: name.
		((mod
			  effectiveAttrsFor: (fn at: #attrs)
			  groups: (fn at: #attrGroups)) includes: 'returns_twice') ifTrue: [
			errors add:
				'L' , (fn at: #lineNo) printString
				, ': forbidden `returns_twice` attribute on @' , name ] ].

	symCc := Dictionary new: mod decls size + mod funcs size + 8.
	mod decls keysAndValuesDo: [ :name :decl |
		symCc at: name put: (decl at: #cc) ].
	mod funcs keysAndValuesDo: [ :name :fn |
		symCc at: name put: (fn at: #cc) ].

	vmHCount := 0.
	handlerCcFns := 0.
	musttailCalls := 0.
	allocaViolations := 0.

	mod funcOrder do: [ :fname |
		| fn fnCc isHandlerCc counts |
		fn := mod funcs at: fname.
		fnCc := fn at: #cc.
		(fname beginsWith: 'vm_h_224_') ifTrue: [
			errors add:
				'L' , (fn at: #lineNo) printString
				, ': forbidden inline Pass 1 handler @' , fname
				, ' for opcode 224 (extA); 224 must route to interpretGeneric so op 249 (bc_push_full_closure) never runs with extA != 0' ].
		(fname beginsWith: 'vm_h_') ifTrue: [
			vmHCount := vmHCount + 1.
			fnCc = expectedCc ifFalse: [
				errors add:
					'L' , (fn at: #lineNo) printString , ': handler @' , fname
					, ' uses `' , fnCc , '`, expected `' , expectedCc
					, '` for ' , arch ] ].
		(fname = 'llvmir_trampoline_run' and: [ fnCc ~= 'ccc' ]) ifTrue: [
			errors add:
				'L' , (fn at: #lineNo) printString
				, ': @llvmir_trampoline_run must use C calling convention, got `'
				, fnCc , '`' ].
		fnCc = otherCc ifTrue: [
			errors add:
				'L' , (fn at: #lineNo) printString , ': @' , fname
				, ' uses wrong-arch calling convention `' , otherCc
				, '` (expected `' , expectedCc , '`)' ].
		isHandlerCc := fnCc = expectedCc.
		isHandlerCc ifTrue: [ handlerCcFns := handlerCcFns + 1 ].
		counts := self
			          verifyPass1NativeFunctionBody: fn
			          isHandlerCc: isHandlerCc
			          expectedCc: expectedCc
			          otherCc: otherCc
			          symCc: symCc
			          errors: errors.
		musttailCalls := musttailCalls + counts first.
		allocaViolations := allocaViolations + counts second ].

	vmHCount = 0 ifTrue: [
		errors add:
			'Expected > 0 `vm_h_*` handlers in Pass 1 native IR, found 0' ].
	(mod funcs includesKey: 'llvmir_trampoline_run') ifFalse: [
		errors add:
			'Missing `@llvmir_trampoline_run` definition in Pass 1 native IR' ].
	musttailCalls = 0 ifTrue: [
		errors add:
			'Expected > 0 `musttail call ' , expectedCc
			, '` dispatch calls, found 0' ].

	self
		verifyDispatchTableNamed: 'vm_dispatch_s0'
		tosState: 0
		on: mod
		expectedCc: expectedCc
		errors: errors;
		verifyDispatchTableNamed: 'vm_dispatch_s1'
		tosState: 1
		on: mod
		expectedCc: expectedCc
		errors: errors;
		checkHybridJitOutEntryOn: mod arch: arch errors: errors;
		checkStackResetInAsmOf: mod arch: arch errors: errors.
	mod funcOrder do: [ :fname |
		self
			checkHotStateIn: (mod funcs at: fname) errors: errors;
			checkStoreGuardsIn: (mod funcs at: fname) errors: errors ].

	stats
		at: 'vm_h_handlers' put: vmHCount;
		at: 'handler_cc_fns' put: handlerCcFns;
		at: 'musttail_calls' put: musttailCalls;
		at: 'allocas_in_handlers' put: allocaViolations.
	^ { errors asArray. stats }
]

{ #category : 'private - pass1' }
LLVMIRVerifierPass1And2 class >> verifyPass1NativeFunctionBody: fn isHandlerCc: isHandlerCc expectedCc: expectedCc otherCc: otherCc symCc: symCc errors: errors [
	"Verify allocas and call-site CCs/musttail invariants inside `fn`. Answer `{ musttailCount . allocaViolations }`."

	| fname musttailCalls allocaViolations |
	fname := fn at: #name.
	musttailCalls := 0.
	allocaViolations := 0.
	(fn at: #blockOrder) do: [ :blk |
		| insns |
		insns := (fn at: #blocks) at: blk.
		1 to: insns size do: [ :i |
			| pair lineno ins callInfo |
			pair := insns at: i.
			lineno := pair first.
			ins := pair second.
			(isHandlerCc and: [ self isAllocaInsn: ins ]) ifTrue: [
				allocaViolations := allocaViolations + 1.
				errors add:
					'L' , lineno printString , ' (@' , fname
					, '): forbidden `alloca` inside `' , expectedCc
					, '` musttail function' ].
			callInfo := self matchCallInsn: ins.
			(callInfo notNil and: [
				 (LLVMIRVerifier containsWord: 'asm' in: callInfo third) not ])
				ifTrue: [
					| resVar tailKw rest tgtPair target callCc |
					resVar := callInfo first.
					tailKw := callInfo second.
					rest := callInfo third.
					tgtPair := self findCallTargetIn: rest.
					target := tgtPair first.
					callCc := LLVMIRVerifier extractCcFromPrefix: tgtPair second.
					callCc = otherCc ifTrue: [
						errors add:
							'L' , lineno printString , ' (@' , fname
							, '): call uses wrong-arch calling convention `'
							, otherCc , '`: ' , ins ].
					(target beginsWith: '@')
						ifTrue: [
							| callee |
							callee := target copyFrom: 2 to: target size.
							((symCc includesKey: callee) and: [
								 (callee beginsWith: 'llvm.') not ]) ifTrue: [
								callCc = (symCc at: callee) ifFalse: [
									errors add:
										'L' , lineno printString , ' (@' , fname
										, '): call-site CC `' , callCc
										, '` mismatches callee @' , callee , ' CC `'
										, (symCc at: callee) , '`: ' , ins ] ].
							((callee beginsWith: 'vm_h_') and: [
								 tailKw ~= 'musttail' ]) ifTrue: [
								errors add:
									'L' , lineno printString , ' (@' , fname
									, '): non-musttail call to handler ' , target
									, ': ' , ins ] ]
						ifFalse: [
							((target beginsWith: '%') and: [
								 isHandlerCc and: [ callCc ~= expectedCc ] ])
								ifTrue: [
									((fname = 'llvmir_aot_exec_e0_impl' or: [
										  fname = 'llvmir_aot_exec_e0' ]) and: [
										 target = '%aot_fn' ]) ifFalse: [
										errors add:
											'L' , lineno printString , ' (@' , fname
											, '): indirect call to ' , target , ' in `'
											, expectedCc , '` function lacks `'
											, expectedCc
											, '`/musttail (and is not allowlisted): '
											, ins ] ] ].
					callCc = expectedCc ifTrue: [
						isHandlerCc
							ifTrue: [
								tailKw = 'musttail'
									ifFalse: [
										errors add:
											'L' , lineno printString , ' (@' , fname
											, '): `' , expectedCc , '` call inside `'
											, expectedCc
											, '` function must be `musttail` (got `'
											, (tailKw isEmpty
													 ifTrue: [ 'call' ]
													 ifFalse: [ tailKw ]) , '`): ' , ins ]
									ifTrue: [
										musttailCalls := musttailCalls + 1.
										i + 1 > insns size
											ifTrue: [
												errors add:
													'L' , lineno printString , ' (@'
													, fname
													, '): `musttail` call not followed by `ret`: '
													, ins ]
											ifFalse: [
												| nxtPair retVar |
												nxtPair := insns at: i + 1.
												retVar := self matchRetValIn: nxtPair second.
												(retVar isNil or: [
													 resVar notNil and: [ retVar ~= resVar ] ])
													ifTrue: [
														errors add:
															'L' , nxtPair first printString
															, ' (@' , fname
															, '): `musttail` call result '
															, (resVar ifNil: [ 'nil' ])
															, ' must be immediately returned (got: '
															, nxtPair second , ')' ] ] ] ]
							ifFalse: [
								(fname = 'llvmir_trampoline_run' and: [
									 target = '@llvmir_enter_s0' ]) ifFalse: [
									errors add:
										'L' , lineno printString , ' (@' , fname
										, '): unexpected `' , expectedCc
										, '` call from C-CC function to ' , target
										, ': ' , ins ] ] ] ] ] ].
	^ { musttailCalls. allocaViolations }
]

{ #category : 'mode 2 - pass1-wasm' }
LLVMIRVerifierPass1And2 class >> verifyPass1WasmOn: mod canonicalPath: canonicalPathOrNil [

	^ self
		  verifyPass1WasmOn: mod
		  canonicalPath: canonicalPathOrNil
		  strictHeartbeatSites: true
		  repoRoot: nil
		  warningStream: Stdio stderr
]

{ #category : 'mode 2 - pass1-wasm' }
LLVMIRVerifierPass1And2 class >> verifyPass1WasmOn: mod canonicalPath: canonicalPathOrNil strictHeartbeatSites: strictHbSites repoRoot: repoRootOrNil warningStream: warnStream [

	| errors stats hbBlocks fn dispInsns inSw doneSw defaultLbl cases keepBarriers |
	errors := OrderedCollection new.
	stats := Dictionary new.

	LLVMIRVerifier
		checkDatalayoutAndTripleOn: mod
		expectedSubstrings: #( 'wasm64-unknown-emscripten' )
		canonicalPath: canonicalPathOrNil
		matchOnlyIfTripleMatches: true
		errors: errors;
		checkZeroNounwindOn: mod errors: errors;
		checkNoNoreturnOnRuntimeOn: mod errors: errors.
	hbBlocks := LLVMIRVerifier
		            checkHeartbeatIrOn: mod
		            expectPresent: true
		            errors: errors
		            stats: stats.
	self
		checkPrepareInterpFileIfPresentForCanonical: canonicalPathOrNil
		errors: errors
		repoRoot: repoRootOrNil
		warningStream: warnStream.

	strictHbSites ifTrue: [
		| hasS0Bj hasS1Bj |
		hasS0Bj := hbBlocks anySatisfy: [ :b | b includesSubstring: 'op225_s0' ].
		hasS1Bj := hbBlocks anySatisfy: [ :b | b includesSubstring: 'op225_s1' ].
		((hasS0Bj and: [ hasS1Bj ]) not and: [ hbBlocks size < 4 ]) ifTrue: [
			errors add:
				'Pass 1 Wasm heartbeat missing expected coverage (need TOS=0 & TOS=1 back-jumps + activations; found blocks: '
				, hbBlocks asArray sorted printString , ')' ] ].

	(mod funcs includesKey: 'llvmir_trampoline_run') ifFalse: [
		errors add: 'Missing `@llvmir_trampoline_run` in Pass 1 Wasm IR'.
		^ { errors asArray. stats } ].
	fn := mod funcs at: 'llvmir_trampoline_run'.
	((fn at: #blocks) includesKey: 'dispatch') ifFalse: [
		errors add:
			'L' , (fn at: #lineNo) printString
			, ': missing `dispatch:` block in @llvmir_trampoline_run'.
		^ { errors asArray. stats } ].

	dispInsns := (fn at: #blocks) at: 'dispatch'.
	inSw := false.
	doneSw := false.
	defaultLbl := nil.
	cases := Dictionary new.
	dispInsns do: [ :pair |
		doneSw ifFalse: [
			| lineno ins |
			lineno := pair first.
			ins := pair second.
			inSw
				ifFalse: [
					(self matchSwitchStartIn: ins) ifNotNil: [ :dlbl |
						inSw := true.
						defaultLbl := dlbl ] ]
				ifTrue: [
					ins = ']'
						ifTrue: [
							inSw := false.
							doneSw := true ]
						ifFalse: [
							(self matchSwitchCaseIn: ins)
								ifNotNil: [ :cp |
									(cases includesKey: cp first) ifTrue: [
										errors add:
											'L' , lineno printString
											, ': duplicate dispatch switch case '
											, cp first printString ].
									cases at: cp first put: cp second ]
								ifNil: [
									errors add:
										'L' , lineno printString
										, ': malformed switch case line: ' , ins ] ] ] ] ].

	defaultLbl
		ifNil: [
			errors add:
				'Missing `switch` instruction in `dispatch:` block of @llvmir_trampoline_run' ]
		ifNotNil: [
			| s0Cases s1Cases |
			((fn at: #blocks) includesKey: defaultLbl) ifFalse: [
				errors add:
					'Dispatch switch default label `%' , defaultLbl
					, '` not defined in @llvmir_trampoline_run' ].
			s0Cases := (cases keys select: [ :c | c >= 0 and: [ c < 256 ] ]) asSet.
			s1Cases := ((cases keys select: [ :c | c >= 256 and: [ c < 512 ] ])
				            collect: [ :c | c - 256 ]) asSet.
			(s0Cases isEmpty or: [ s1Cases isEmpty ]) ifTrue: [
				errors add:
					'Dispatch switch must cover both TOS=0 and TOS=1 states (got s0='
					, s0Cases size printString , ', s1='
					, s1Cases size printString , ')' ].
			s0Cases = s1Cases ifFalse: [
				| symdiff |
				symdiff := ((s0Cases difference: s1Cases) union:
					            (s1Cases difference: s0Cases)) asArray sorted.
				errors add:
					'Dispatch switch TOS=0 and TOS=1 opcode sets differ (symdiff='
					, (symdiff first: (10 min: symdiff size)) printString , ')' ].
			(canonicalPathOrNil notNil and: [
				 canonicalPathOrNil isNotEmpty and: [
					 cases size ~= 468 or: [
						 s0Cases size ~= 234 or: [ s1Cases size ~= 234 ] ] ] ])
				ifTrue: [
					errors add:
						'Pass 1 Wasm dispatch switch must cover all 468 opcode*TOS cases (234 s0 + 234 s1) when --canonical is provided, got '
						, cases size printString , ' (s0='
						, s0Cases size printString , ', s1='
						, s1Cases size printString , ')' ].
			((s0Cases includes: 224) or: [ s1Cases includes: 224 ]) ifTrue: [
				errors add:
					'Pass 1 Wasm dispatch switch must not map opcode 224 (extA) inline so op 249 (bc_push_full_closure) is never entered with extA != 0' ].
			cases keys sorted do: [ :cid |
				| clbl tosTag |
				clbl := cases at: cid.
				((fn at: #blocks) includesKey: clbl) ifFalse: [
					errors add:
						'Dispatch switch case ' , cid printString
						, ' targets undefined label `%' , clbl , '`' ].
				tosTag := '_s' , (cid // 256) printString.
				(clbl includesSubstring: tosTag) ifFalse: [
					errors add:
						'Dispatch switch case ' , cid printString
						, ' targets label `%' , clbl , '` without expected `'
						, tosTag , '` TOS tag' ] ] ].

	keepBarriers := 0.
	(fn at: #blockOrder) do: [ :blk |
		((fn at: #blocks) at: blk) do: [ :pair |
			((pair second) includesSubstring: 'call i32 asm "", "=r,0"(i32 ')
				ifTrue: [ keepBarriers := keepBarriers + 1 ] ] ].
	keepBarriers = 0 ifTrue: [
		errors add:
			'Missing KEEP(bc) inline-asm barrier (`call i32 asm "", "=r,0"`) in @llvmir_trampoline_run' ].

	stats
		at: 'switch_cases' put: cases size;
		at: 'keep_barriers' put: keepBarriers.
	^ { errors asArray. stats }
]

{ #category : 'mode 3 - pass2-stencils' }
LLVMIRVerifierPass1And2 class >> verifyPass2StencilsHeader: hdrText arch: arch jitIncText: jitIncOrNil [

	| errors stats enumVals countSym stCount relocMap descs widthMap totalRelocs holeColdStencils tstbr14Cold gotRelocs usedHoles |
	errors := OrderedCollection new.
	stats := Dictionary new.
	enumVals := self parseStencilEnumsIn: hdrText.
	countSym := 'ST_' , arch asUppercase , '_COUNT'.
	stCount := enumVals at: countSym ifAbsent: [ nil ].
	relocMap := self parseStencilRelocArraysIn: hdrText.
	descs := self
		         parseStencilDescriptorsIn: hdrText
		         enumValues: enumVals
		         errors: errors.

	descs isEmpty ifTrue: [
		errors add:
			'Parsed 0 stencil descriptors from stencils header (format mismatch or empty header)'.
		^ { errors asArray. stats } ].
	(stCount notNil and: [ descs size ~= stCount ]) ifTrue: [
		errors add:
			'Stencil descriptor count (' , descs size printString , ') != '
			, countSym , ' (' , stCount printString , ')' ].

	widthMap := self relocByteWidthMap.
	totalRelocs := 0.
	holeColdStencils := 0.
	tstbr14Cold := 0.
	gotRelocs := 0.
	usedHoles := Set new.

	descs do: [ :desc |
		| stName size numRelocs rptr compIdx rels hasHoleCold prevEnd |
		stName := desc first.
		size := desc second.
		numRelocs := desc third.
		rptr := desc fourth.
		compIdx := desc fifth.
		rels := relocMap at: stName ifAbsent: [ #(  ) ].
		rptr = 'NULL'
			ifTrue: [
				numRelocs = 0 ifFalse: [
					errors add:
						'Stencil ''' , stName
						, ''' has NULL relocs pointer but num_relocs='
						, numRelocs printString ] ]
			ifFalse: [
				rels size = numRelocs ifFalse: [
					errors add:
						'Stencil ''' , stName , ''' descriptor num_relocs='
						, numRelocs printString , ' != parsed array len='
						, rels size printString ] ].

		hasHoleCold := false.
		prevEnd := -1.
		rels do: [ :rel |
			| off kind hole addend width |
			off := rel first.
			kind := rel second.
			hole := rel third.
			addend := rel fourth.
			totalRelocs := totalRelocs + 1.
			usedHoles add: hole.
			(kind includesSubstring: '_GOT_') ifTrue: [
				gotRelocs := gotRelocs + 1.
				errors add:
					'Stencil ''' , stName , ''' uses forbidden GOT relocation '
					, kind , ' for ' , hole , ' at +' , off printString ].
			(arch = 'aarch64' and: [
				 kind = 'RELOC_A64_TSTBR14' and: [ hole = 'HOLE_COLD' ] ])
				ifTrue: [
					tstbr14Cold := tstbr14Cold + 1.
					errors add:
						'Stencil ''' , stName
						, ''' has forbidden RELOC_A64_TSTBR14 targeting HOLE_COLD at +'
						, off printString , ' (+-32KB range limit)' ].
			(arch = 'x86_64' and: [
				 kind = 'RELOC_X64_REL32' or: [ kind = 'RELOC_X64_PC32' ] ])
				ifTrue: [
					(kind = 'RELOC_X64_PC32' and: [ hole = 'HOLE_PIC0' ])
						ifTrue: [
							(addend between: -4 and: 124) ifFalse: [
								errors add:
									'Stencil ''' , stName , ''' has ' , kind
									, ' for HOLE_PIC0 at +' , off printString
									, ' with out-of-range addend=' , addend printString
									, ' (expected -4..124)' ] ]
						ifFalse: [
							addend = -4 ifFalse: [
								errors add:
									'Stencil ''' , stName , ''' has ' , kind , ' at +'
									, off printString , ' with addend='
									, addend printString , ' (expected -4)' ] ] ].
			width := widthMap at: kind ifAbsent: [ nil ].
			width
				ifNil: [
					errors add:
						'Stencil ''' , stName , ''' uses unknown reloc kind '''
						, kind , '''' ]
				ifNotNil: [
					off + width > size ifTrue: [
						errors add:
							'Stencil ''' , stName , ''' reloc ' , kind , '@'
							, off printString , '..' , (off + width) printString
							, ' exceeds stencil size ' , size printString ].
					off < prevEnd ifTrue: [
						errors add:
							'Stencil ''' , stName
							, ''' relocs unsorted or overlapping at +'
							, off printString , ' (prev end ' , prevEnd printString
							, ')' ].
					prevEnd := off + width ].
			hole = 'HOLE_COLD' ifTrue: [ hasHoleCold := true ] ].

		hasHoleCold
			ifTrue: [
				holeColdStencils := holeColdStencils + 1.
				compIdx = 16rFFFF
					ifTrue: [
						errors add:
							'Stencil ''' , stName
							, ''' has HOLE_COLD relocation(s) but cold_companion == 0xFFFFU' ]
					ifFalse: [
						compIdx >= descs size
							ifTrue: [
								errors add:
									'Stencil ''' , stName , ''' cold_companion='
									, compIdx printString
									, ' out of bounds (ST_COUNT='
									, descs size printString , ')' ]
							ifFalse: [
								| compName compRels |
								compName := (descs at: compIdx + 1) first.
								compRels := relocMap at: compName ifAbsent: [ #(  ) ].
								(compRels anySatisfy: [ :cr | cr third = 'HOLE_COLD' ])
									ifTrue: [
										errors add:
											'Stencil ''' , stName
											, ''' cold_companion ''' , compName
											, ''' itself contains HOLE_COLD' ].
								(self isColdStencilName: compName) ifFalse: [
									errors add:
										'Stencil ''' , stName , ''' cold_companion '''
										, compName
										, ''' is not a cold/slow/fallback stencil' ].
								(compName beginsWith: 'stencil_jit_cold_fallback_')
									ifTrue: [
										((stName endsWith: '_s0') and: [
											 (compName endsWith: '_s0') not ]) ifTrue: [
											errors add:
												'Stencil ''' , stName
												, ''' TOS mismatch with companion '''
												, compName , '''' ].
										((stName endsWith: '_s1') and: [
											 (compName endsWith: '_s1') not ]) ifTrue: [
											errors add:
												'Stencil ''' , stName
												, ''' TOS mismatch with companion '''
												, compName , '''' ] ]
									ifFalse: [
										((stName beginsWith: 'stencil_return_top_')
											 and: [
												 (stName endsWith: '_s1') and: [
													 (compName includesSubstring:
														  '_slow_s1_') not ] ]) ifTrue: [
											errors add:
												'Stencil ''' , stName
												, ''' return_top_s1 must pair with *_slow_s1_*, got '''
												, compName , '''' ] ] ] ] ]
			ifFalse: [
				compIdx = 16rFFFF ifFalse: [
					errors add:
						'Stencil ''' , stName
						, ''' has no HOLE_COLD relocation but cold_companion='
						, compIdx printString , ' (expected 0xFFFFU)' ] ] ].

	holeColdStencils = 0 ifTrue: [
		errors add:
			'Expected > 0 stencils with HOLE_COLD relocations in stencils header, found 0' ].

	jitIncOrNil ifNotNil: [
		| jitCode |
		jitCode := LLVMIRVerifier stripCComments: jitIncOrNil.
		usedHoles asArray sorted do: [ :hole |
			(self findHoleCaseOrEqFor: hole in: jitCode) ifFalse: [
				errors add:
					'Hole ''' , hole
					, ''' used in stencils header has no `case ' , hole
					, ':` / `== ' , hole , '` handler in jit_pass2.inc' ] ].
		self verifyJitIncOutEntryClears: jitCode errors: errors ].

	stats
		at: 'stencils' put: descs size;
		at: 'total_relocs' put: totalRelocs;
		at: 'hole_cold_stencils' put: holeColdStencils;
		at: 'tstbr14_cold' put: tstbr14Cold;
		at: 'got_relocs' put: gotRelocs.
	^ { errors asArray. stats }
]

{ #category : 'mode 3 - pass2-stencils' }
LLVMIRVerifierPass1And2 class >> verifyPass2StencilsLlOn: mod arch: arch [

	| errors stats tripleSubs rsbCalls |
	errors := OrderedCollection new.
	stats := Dictionary new.
	tripleSubs := arch = 'x86_64'
		              ifTrue: [ #( 'x86_64' ) ]
		              ifFalse: [ #( 'aarch64' 'arm64' ) ].
	LLVMIRVerifier
		checkDatalayoutAndTripleOn: mod
		expectedSubstrings: tripleSubs
		canonicalPath: nil
		errors: errors;
		checkHeartbeatIrOn: mod
		expectPresent: false
		errors: errors
		stats: stats.

	rsbCalls := 0.
	mod funcOrder do: [ :fname |
		| fn |
		fn := mod funcs at: fname.
		(fn at: #blockOrder) do: [ :blk |
			((fn at: #blocks) at: blk) do: [ :pair |
				| lineno ins asmPair |
				lineno := pair first.
				ins := pair second.
				asmPair := self extractAsmStringsIn: ins.
				asmPair ifNotNil: [
					| asmStr constraints parts |
					asmStr := asmPair first.
					constraints := asmPair second.
					(arch = 'x86_64' and: [ self x64RsbAsmMatches: asmStr ])
						ifTrue: [
							rsbCalls := rsbCalls + 1.
							parts := (constraints splitOn: $,) collect: #trimBoth.
							(parts includes: '={rbp}') ifFalse: [
								errors add:
									'L' , lineno printString , ' (@' , fname
									, '): x86-64 RSB call inline-asm missing `={rbp}` output constraint: "'
									, constraints , '"' ] ]
						ifFalse: [
							(arch = 'aarch64' and: [
								 self a64RsbAsmMatches: asmStr ]) ifTrue: [
								rsbCalls := rsbCalls + 1.
								parts := (constraints splitOn: $,) collect: #trimBoth.
								((parts includes: '={x16}') and: [
									 parts includes: '={x21}' ]) ifFalse: [
									errors add:
										'L' , lineno printString , ' (@' , fname
										, '): AArch64 RSB call inline-asm missing `={x16}` and/or `={x21}` output constraint: "'
										, constraints , '"' ] ] ] ] ] ] ].

	rsbCalls = 0 ifTrue: [
		errors add:
			'Expected > 0 RSB call inline-asm sites in ' , arch
			, ' stencils IR, found 0' ].
	stats at: 'rsb_calls' put: rsbCalls.
	^ { errors asArray. stats }
]

{ #category : 'mode 1 - pass1-native' }
LLVMIRVerifierPass1And2 class >> verifyPrepareInterpExta: prepText errors: errors [

	| active |
	active := String streamContents: [ :out |
		          prepText linesDo: [ :raw |
			          | s |
			          s := raw trimLeft.
			          ((s beginsWith: '#') and: [ (s beginsWith: '#(') not ])
				          ifFalse: [
					          out
						          nextPutAll: raw;
						          lf ] ] ].
	(self hasExtABytecodeCase225GuardIn: active) ifFalse: [
		errors add:
			'LLVMInterpPreparer missing `("extABytecode", "case 225:")` rewrite guard (op 224 extA + op 249 pushFullClosure atomicity)' ].
	((active includesSubstring: 'llvmirGenericExt:') and: [
		 active includesSubstring: 'goto llvmirGenericExt;' ]) ifFalse: [
		errors add:
			'LLVMInterpPreparer missing `llvmirGenericExt:` / `goto llvmirGenericExt;` loop so extA (224) never leaks into Pass 1 op 249' ]
]

{ #category : 'private - pass2' }
LLVMIRVerifierPass1And2 class >> x64RsbAsmMatches: asmStr [
	"Match `(?:^|[^a-zA-Z_])callq?\s*\*`."

	| pos n hit |
	(asmStr includesSubstring: 'call') ifFalse: [ ^ false ].
	n := asmStr size.
	pos := 1.
	[
		hit := asmStr findString: 'call' startingAt: pos.
		hit > 0 ] whileTrue: [
		(hit = 1 or: [
			 (LLVMIRVerifier isAlphaOrUnderscore: (asmStr at: hit - 1)) not ])
			ifTrue: [
				| p |
				p := hit + 4.
				(p <= n and: [ (asmStr at: p) == $q ]) ifTrue: [ p := p + 1 ].
				p := LLVMIRVerifier skipSeparatorsIn: asmStr startingAt: p.
				(p <= n and: [ (asmStr at: p) == $* ]) ifTrue: [ ^ true ] ].
		pos := hit + 1 ].
	^ false
]

{ #category : 'private - pass1' }
LLVMIRVerifierPass1And2 class >> checkStackResetInAsmOf: mod arch: arch errors: errors [
	"Each wrapper `X: ... jmp X_impl` of Pass 1 (--jit) must first drop the frames of the JIT: load sp from st->jitBaseRsp"

	| label reset resets offset |
	offset := LLVMHotStateOffsets offJitBasersp printString.
	resets := arch = 'x86_64'
		          ifTrue: [ { ('movq ' , offset , '(%r13), %rsp') } ]
		          ifFalse: [ { ('ldp x16, x30, [x20, #' , offset , ']'). 'mov sp, x16' } ].
	label := nil.
	reset := 0.
	mod moduleAsmLines do: [ :line |
		| text |
		text := ((line copyAfter: $") copyUpTo: $") trimBoth.
		(text endsWith: ':')
			ifTrue: [
				label := text allButLast.
				reset := 0 ]
			ifFalse: [
				(reset < resets size and: [ text = (resets at: reset + 1) ]) ifTrue: [ reset := reset + 1 ].
				(label notNil and: [
					 (text = ('jmp ' , label , '_impl') or: [ text = ('b ' , label , '_impl') ]) and: [
						 reset < resets size ] ]) ifTrue: [
					errors add: 'module asm: ' , label , ' does not reset the stack pointer before its jump (`'
						, (resets at: reset + 1) , '`)' ] ] ]
]

{ #category : 'private - pass1' }
LLVMIRVerifierPass1And2 class >> checkHotStateIn: fn errors: errors [
	"1. An ip, sp, fp or method that the C runtime leaves in st->out_* must go to the parameter of the same meaning in a tail call.
	 2. Another thread changes stackLimit, so each load of it must be volatile."

	| fieldOffsets loadedFrom positions |
	fieldOffsets := Dictionary new.
	loadedFrom := Dictionary new.
	positions := Dictionary new
		             at: LLVMHotStateOffsets offOutIp put: 2;
		             at: LLVMHotStateOffsets offOutSp put: 3;
		             at: LLVMHotStateOffsets offOutFp put: 4;
		             at: LLVMHotStateOffsets offOutMethod put: 6;
		             yourself.
	(fn at: #blockOrder) do: [ :blk |
		((fn at: #blocks) at: blk) do: [ :pair |
			| ins assign |
			ins := pair second.
			assign := LLVMIRVerifier parseLhsAssignIn: ins.
			assign ifNotNil: [
				| toks source |
				toks := assign second substrings: ' ,'.
				((assign second beginsWith: 'getelementptr inbounds i8, ptr %vm, i64 ') and: [
					 toks last isAllDigits ]) ifTrue: [
					fieldOffsets at: assign first put: toks last asInteger ].
				toks first = 'load' ifTrue: [
					source := toks at: (toks indexOf: 'ptr' startingAt: (toks second = 'volatile'
							              ifTrue: [ 4 ]
							              ifFalse: [ 3 ])) + 1 ifAbsent: [ '' ].
					fieldOffsets at: source ifPresent: [ :offset |
						loadedFrom at: assign first put: offset ].
					((loadedFrom at: source ifAbsent: [ nil ]) = LLVMHotStateOffsets offStackLimP
						 and: [ toks second ~= 'volatile' ]) ifTrue: [
						errors add: 'L' , pair first printString , ' (@' , (fn at: #name)
							, '): load of stackLimit is not `volatile`: ' , ins ] ] ].
			(ins includesSubstring: 'musttail call ') ifTrue: [
				| args |
				args := ((ins copyAfter: $() copyUpTo: $)) substrings: ','.
				args size = 6 ifTrue: [
					args withIndexDo: [ :arg :index |
						| offset |
						offset := loadedFrom at: arg substrings last ifAbsent: [ nil ].
						(positions at: offset ifAbsent: [ index ]) = index ifFalse: [
							errors add: 'L' , pair first printString , ' (@' , (fn at: #name)
								, '): argument ' , index printString , ' comes from st->out_* field at offset '
								, offset printString , ', which belongs to argument '
								, (positions at: offset) printString , ': ' , ins ] ] ] ] ] ]
]

{ #category : 'private - pass1' }
LLVMIRVerifierPass1And2 class >> checkStoreGuardsIn: fn errors: errors [
	"No branch of a handler has a constant condition, because that switches a check off. A handler that stores into an object tests whether the object is immutable (instance variables only) and has a write barrier, which compares with the start of the permanent space.
	 Other wrong operands or offsets are for scripts/run-diff-fuzz.sh to find."

	| name immutable barrier report |
	name := fn at: #name.
	(name beginsWith: 'vm_h_') ifFalse: [ ^ self ].
	immutable := barrier := false.
	report := [ :lineNo :text |
	          errors add: 'L' , lineNo printString , ' (@' , name , '): ' , text ].
	(fn at: #blockOrder) do: [ :blk |
		((fn at: #blocks) at: blk) do: [ :pair |
			| ins |
			ins := pair second.
			((ins beginsWith: 'br i1 true,') or: [ ins beginsWith: 'br i1 false,' ]) ifTrue: [
				report value: pair first value: 'branch with a constant condition: ' , ins ].
			((ins includesSubstring: ' = and i32 %') and: [ ins endsWith: ', 8388608' ]) ifTrue: [
				immutable := true ].
			(ins endsWith: 'ptr %vm, i64 ' , LLVMHotStateOffsets offPermStart printString) ifTrue: [
				barrier := true ] ] ].
	((name includesSubstring: '_store_ivar_') and: [ immutable not ]) ifTrue: [
		report value: (fn at: #lineNo) value: 'store without a test for an immutable receiver' ].
	(((name includesSubstring: '_store_ivar_') or: [ name includesSubstring: '_store_remote_temp_' ])
		 and: [ barrier not ]) ifTrue: [
		report value: (fn at: #lineNo) value: 'store without a write barrier' ]
]
