"
Deterministic, platform-independent seeded random Smalltalk SistaV1 expression
and block-AST generator for cross-tier differential fuzzing, porting
`RandomASTGenerator` from the former Python tool `diff_fuzz.py`.

Uses a self-contained 64-bit SplitMix64 PRNG so identical `--seed` and `--cases`
values emit bit-identical test corpora across Pharo 12-15, x86-64, AArch64, and
WebAssembly without relying on image-version-dependent `Random` implementations.

Generates bounded SistaV1 methods exercising temps, `SmallInteger` 61-bit
overflow boundaries, `SmallFloat64`/`BoxedFloat64` specials (`-0.0`, `NaN`,
`Infinity`, denormals), bitwise shifts/masks, loops (`to:do:`, `to:by:do:`,
`whileTrue:`, `collect:`, `inject:into:`, `keysAndValuesDo:`, `associationsDo:`),
nested full/clean closures and remote temp vectors, `Array` and `ByteArray`
reads/writes, `Point` arithmetic, `thisContext` inspection, short-circuit
booleans, `ifNil:ifNotNil:`, non-local returns (`^`), and `on: Error do:`
exception handlers.
"
Class {
	#name : 'LLVMDiffFuzzRandomASTGenerator',
	#superclass : 'Object',
	#instVars : [
		'seed',
		'rngState',
		'tempNames'
	],
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'constants' }
LLVMDiffFuzzRandomASTGenerator class >> baseTempNames [

	^ #( 't1' 't2' 't3' 't4' 'acc' 'arr' 'ba' 'dict' )
]

{ #category : 'constants' }
LLVMDiffFuzzRandomASTGenerator class >> boundaryInts [

	^ #( '0' '1' '-1' '2' '-2' '3' '7' '15' '16' '255' '256' '-128'
	     '100000' '-100000' '16r3FFFFFFF' 'SmallInteger maxVal'
	     '(SmallInteger maxVal - 1)' 'SmallInteger minVal'
	     '(SmallInteger minVal + 1)' )
]

{ #category : 'formatting' }
LLVMDiffFuzzRandomASTGenerator class >> formatCaseBodyWithTemps: tempList statements: stmtList returnExpr: retExprString [

	^ String streamContents: [ :s |
		  (tempList notNil and: [ tempList isEmpty not ]) ifTrue: [
			  s nextPutAll: '| '.
			  tempList
				  do: [ :t | s nextPutAll: t ]
				  separatedBy: [ s space ].
			  s
				  nextPutAll: ' |';
				  lf ].
		  stmtList do: [ :st |
			  s
				  nextPutAll: st;
				  lf ].
		  s nextPutAll: retExprString ]
]

{ #category : 'generating' }
LLVMDiffFuzzRandomASTGenerator class >> generateCases: countInteger seed: seedInteger [

	^ (self seed: seedInteger) generateCases: countInteger
]

{ #category : 'constants' }
LLVMDiffFuzzRandomASTGenerator class >> safeInts [

	^ #( '0' '1' '-1' '2' '3' '5' '7' '-4' '12' '19' )
]

{ #category : 'instance creation' }
LLVMDiffFuzzRandomASTGenerator class >> seed: anInteger [

	^ self new initializeWithSeed: anInteger
]

{ #category : 'constants' }
LLVMDiffFuzzRandomASTGenerator class >> specialFloats [

	^ #( '0.0' '-0.0' '1.0' '-1.5' '2.5' '0.125' 'Float infinity'
	     'Float negativeInfinity' 'Float nan' 'Float fminDenormalized' )
]

{ #category : 'prng' }
LLVMDiffFuzzRandomASTGenerator >> chooseFrom: aSequence [

	^ aSequence at: (self nextIntFrom: 1 to: aSequence size)
]

{ #category : 'private' }
LLVMDiffFuzzRandomASTGenerator >> formatCaseIdForIndex: zeroBasedIndex [

	| s |
	s := zeroBasedIndex printString.
	[ s size < 3 ] whileTrue: [ s := '0' , s ].
	^ 'r' , s
]

{ #category : 'private - expressions' }
LLVMDiffFuzzRandomASTGenerator >> genBoolExprAtDepth: depth [

	| a b op |
	depth >= 2 ifTrue: [
		a := self chooseFrom: #( 't1' 't2' '0' '1' '-1' ).
		b := self chooseFrom: #( 't2' 't3' '0' '5' ).
		op := self chooseFrom: #( '<' '<=' '>' '>=' '=' '~=' ).
		^ '(' , a , ' ' , op , ' ' , b , ')' ].
	a := self genNumExpr.
	b := self genNumExpr.
	op := self chooseFrom: #( '<' '<=' '>' '>=' '=' '~=' '==' '~~' ).
	^ '(' , a , ' ' , op , ' ' , b , ')'
]

{ #category : 'private - statements' }
LLVMDiffFuzzRandomASTGenerator >> genCollectionOrLoopStmt: kind at: idx extraTemps: extraTemps [

	| idxStr |
	idxStr := idx printString.
	kind = 'todo_loop' ifTrue: [
		| n variant |
		n := self nextIntFrom: 3 to: 18.
		variant := self chooseFrom:
			           #( 'sum' 'sum_cond' 'remote_nil' 'nlr_guard' ).
		variant = 'sum' ifTrue: [
			^ '1 to: ' , n printString , ' do: [ :i_' , idxStr
			  , ' | acc := acc + i_' , idxStr , ' ].' ].
		variant = 'sum_cond' ifTrue: [
			^ '1 to: ' , n printString , ' do: [ :i_' , idxStr , ' | (i_'
			  , idxStr , ' bitAnd: 1) = 0 ifTrue: [ acc := acc + i_' , idxStr
			  , ' ] ifFalse: [ t1 := t1 - 1 ] ].' ].
		variant = 'remote_nil' ifTrue: [
			^ '1 to: ' , n printString , ' do: [ :i_' , idxStr
			  , ' | t2 := t2 + i_' , idxStr , '. nil ].' ].
		self nextFloat < 0.25 ifTrue: [
			| k |
			k := self nextIntFrom: 2 to: n.
			^ '1 to: ' , n printString , ' do: [ :i_' , idxStr
			  , ' | acc := acc + i_' , idxStr , '. i_' , idxStr , ' = '
			  , k printString
			  , ' ifTrue: [ ^ { acc. t1. t2. t3. t4 } ] ].' ].
		^ '1 to: ' , n printString , ' do: [ :i_' , idxStr
		  , ' | acc := acc + (i_' , idxStr , ' * 2) ].' ].
	kind = 'to_by_do_neg' ifTrue: [
		| hi step |
		hi := self nextIntFrom: 8 to: 16.
		step := self chooseFrom: #( '-1' '-2' '-3' ).
		^ hi printString , ' to: 1 by: ' , step , ' do: [ :k_' , idxStr
		  , ' | acc := acc + k_' , idxStr , ' ].' ].
	kind = 'collect_loop' ifTrue: [
		| k |
		k := self chooseFrom: #( '1' '2' '-1' 't1' ).
		^ 'arr := arr collect: [ :e_' , idxStr , ' | e_' , idxStr , ' + '
		  , k , ' ].' ].
	kind = 'inject_loop' ifTrue: [
		^ 'acc := arr inject: acc into: [ :s_' , idxStr , ' :e_' , idxStr
		  , ' | s_' , idxStr , ' + e_' , idxStr , ' ].' ].
	kind = 'dict_loop' ifTrue: [
		| variant |
		variant := self chooseFrom: #( 'kvd_sum' 'kvd_cond' 'assoc' ).
		variant = 'kvd_sum' ifTrue: [
			^ 'dict keysAndValuesDo: [ :k_' , idxStr , ' :v_' , idxStr
			  , ' | acc := acc + v_' , idxStr , ' ].' ].
		variant = 'kvd_cond' ifTrue: [
			^ 'dict keysAndValuesDo: [ :k_' , idxStr , ' :v_' , idxStr
			  , ' | v_' , idxStr , ' > 0 ifTrue: [ t3 := t3 + v_' , idxStr
			  , ' ] ].' ].
		^ 'dict associationsDo: [ :a_' , idxStr , ' | t3 := t3 + a_'
		  , idxStr , ' value ].' ].
	kind = 'while_loop' ifTrue: [
		| limit wName |
		limit := self nextIntFrom: 2 to: 10.
		wName := 'w_' , idxStr.
		extraTemps add: wName.
		^ wName , ' := 0. [ ' , wName , ' < ' , limit printString
		  , ' ] whileTrue: [ ' , wName , ' := ' , wName
		  , ' + 1. acc := acc + ' , wName , ' ].' ].
	^ nil
]

{ #category : 'private - expressions' }
LLVMDiffFuzzRandomASTGenerator >> genIntExprAtDepth: depth [

	| opKind a b op |
	(depth >= 2 or: [ self nextFloat < 0.45 ]) ifTrue: [
		| choice |
		choice := self nextFloat.
		choice < 0.4 ifTrue: [
			^ self chooseFrom: #( 't1' 't2' 't3' 'acc' ) ].
		choice < 0.75 ifTrue: [
			^ self chooseFrom: self class safeInts ].
		^ self chooseFrom: self class boundaryInts ].
	opKind := self chooseFrom:
		          #( 'arith' 'arith' 'bit' 'cond' 'block_val' 'arr_at'
		             'ba_at' 'dict_at' 'size' 'point' ).
	opKind = 'arith' ifTrue: [
		a := self genIntExprAtDepth: depth + 1.
		b := self genIntExprAtDepth: depth + 1.
		op := self chooseFrom: #( '+' '-' '*' ).
		op = '*' ifTrue: [
			b := self chooseFrom: #( '-3' '-1' '0' '1' '2' '3' '7' ) ].
		^ '(' , a , ' ' , op , ' ' , b , ')' ].
	opKind = 'bit' ifTrue: [
		a := self genIntExprAtDepth: depth + 1.
		op := self chooseFrom: #( 'bitAnd:' 'bitOr:' 'bitXor:' 'bitShift:' ).
		op = 'bitShift:' ifTrue: [
			| sh |
			sh := self chooseFrom: #( '0' '1' '2' '3' '-1' '-2' '60' '61' ).
			^ '(' , a , ' asInteger bitShift: ' , sh , ')' ].
		b := self chooseFrom: #( '16rFF' '16r7' '16r55' '-1' '0' ).
		^ '(' , a , ' asInteger ' , op , ' ' , b , ')' ].
	opKind = 'cond' ifTrue: [
		| c t f |
		c := self genBoolExprAtDepth: depth + 1.
		t := self genIntExprAtDepth: depth + 1.
		f := self genIntExprAtDepth: depth + 1.
		^ '(' , c , ' ifTrue: [ ' , t , ' ] ifFalse: [ ' , f , ' ])' ].
	opKind = 'block_val' ifTrue: [
		| k |
		a := self genIntExprAtDepth: depth + 1.
		k := self chooseFrom: #( '1' '2' '-3' '7' ).
		^ '([ :x | x + ' , k , ' ] value: ' , a , ')' ].
	opKind = 'arr_at' ifTrue: [
		^ '(arr at: ' , (self chooseFrom: #( '1' '2' '3' '4' )) , ')' ].
	opKind = 'ba_at' ifTrue: [
		^ '(ba at: ' , (self chooseFrom: #( '1' '2' '3' '4' )) , ')' ].
	opKind = 'dict_at' ifTrue: [
		^ '(dict at: '
		  , (self chooseFrom: #( '#k1' '#k2' '#k3' '#missing' ))
		  , ' ifAbsent: [ 9 ])' ].
	opKind = 'size' ifTrue: [
		^ '(' , (self chooseFrom: #( 'arr' 'ba' 'dict' '''hello''' ))
		  , ' size)' ].
	a := self chooseFrom: #( '1' '2' 't1' ).
	b := self chooseFrom: #( '3' '4' 't2' ).
	^ '((' , a , ' @ ' , b , ') x + (' , a , ' @ ' , b , ') y)'
]

{ #category : 'private - expressions' }
LLVMDiffFuzzRandomASTGenerator >> genNumExpr [

	self nextFloat < 0.35 ifTrue: [
		^ self chooseFrom: self class specialFloats ].
	^ self genIntExprAtDepth: 1
]

{ #category : 'private - statements' }
LLVMDiffFuzzRandomASTGenerator >> genSafeOrSpecialStmt: kind at: idx [

	| idxStr |
	idxStr := idx printString.
	kind = 'nested_closure' ifTrue: [
		| k |
		k := self chooseFrom: #( '1' '3' '-5' '100000' ).
		^ 't3 := ([ :a_' , idxStr , ' | [ :b_' , idxStr
		  , ' | t1 := t1 + 1. a_' , idxStr , ' + b_' , idxStr , ' + ' , k
		  , ' ] value: t2 ] value: t3).' ].
	kind = 'arr_mutate' ifTrue: [
		| pos |
		pos := self nextIntFrom: 1 to: 4.
		^ 'arr at: ' , pos printString , ' put: '
		  , (self genIntExprAtDepth: 1) , '.' ].
	kind = 'ba_mutate' ifTrue: [
		| pos |
		pos := self nextIntFrom: 1 to: 4.
		^ 'ba at: ' , pos printString , ' put: (('
		  , (self genIntExprAtDepth: 1) , ') asInteger bitAnd: 16rFF).' ].
	kind = 'dict_mutate' ifTrue: [
		| key |
		key := self chooseFrom: #( '#k1' '#k2' '#k3' '#k4' '#k5' ).
		^ 'dict at: ' , key , ' put: ' , (self genIntExprAtDepth: 1) , '.' ].
	kind = 'safe_div_or_oob' ifTrue: [
		| variant |
		variant := self nextIntFrom: 1 to: 4.
		variant = 1 ifTrue: [
			^ 't2 := [ t1 // ' , (self chooseFrom: #( '0' '2' '-3' ))
			  , ' ] on: Error do: [ :e | -77 ].' ].
		variant = 2 ifTrue: [
			^ 't2 := [ arr at: ' , (self chooseFrom: #( '0' '2' '99' ))
			  , ' ] on: Error do: [ :e | -88 ].' ].
		variant = 3 ifTrue: [
			^ 't2 := [ #(1 2) at: 1 put: 9 ] on: Error do: [ :e | -99 ].' ].
		^ 't2 := [ ba at: ' , (self chooseFrom: #( '0' '2' '9' ))
		  , ' put: ' , (self chooseFrom: #( '0' '256' '-1' ))
		  , ' ] on: Error do: [ :e | -66 ].' ].
	kind = 'ctx_read' ifTrue: [
		^ 't3 := t3 + (thisContext stackPtr >= 0 ifTrue: [ 1 ] ifFalse: [ 0 ]).' ].
	kind = 'bool_shortcircuit' ifTrue: [
		| op |
		op := self chooseFrom: #( 'and:' 'or:' ).
		^ '(' , (self genBoolExprAtDepth: 1) , ' ' , op
		  , ' [ t1 := t1 + 1. ' , (self genBoolExprAtDepth: 1)
		  , ' ]) ifTrue: [ acc := acc + 1 ] ifFalse: [ acc := acc - 1 ].' ].
	kind = 'if_nil_op' ifTrue: [
		| val |
		val := self chooseFrom:
			       #( 'nil' 't1' '(dict at: #missing ifAbsent: [ nil ])' ).
		^ 't2 := (' , val , ' ifNil: [ 7 ] ifNotNil: [ :v_' , idxStr
		  , ' | v_' , idxStr , ' + 1 ]).' ].
	kind = 'mixed_arr_loop' ifTrue: [
		^ 't4 := ({ 1. 1.5. -2. 0.5 } inject: 0.0 into: [ :s_' , idxStr
		  , ' :e_' , idxStr , ' | s_' , idxStr , ' + e_' , idxStr , ' ]).' ].
	^ 't2 := t2 + (''abracadabra'' indexOf: $r startingAt: 1).'
]

{ #category : 'private - statements' }
LLVMDiffFuzzRandomASTGenerator >> genStmtAt: idx extraTemps: extraTemps [

	| kind loopStmt |
	kind := self chooseFrom:
		        #( 'assign_int' 'assign_int' 'assign_float' 'if_branch'
		           'todo_loop' 'to_by_do_neg' 'collect_loop' 'inject_loop'
		           'dict_loop' 'while_loop' 'nested_closure' 'arr_mutate'
		           'ba_mutate' 'dict_mutate' 'safe_div_or_oob' 'ctx_read'
		           'string_op' 'bool_shortcircuit' 'if_nil_op'
		           'mixed_arr_loop' ).
	kind = 'assign_int' ifTrue: [
		| lhs |
		lhs := self chooseFrom: #( 't1' 't2' 't3' 'acc' ).
		^ lhs , ' := ' , (self genIntExprAtDepth: 0) , '.' ].
	kind = 'assign_float' ifTrue: [
		| op |
		op := self chooseFrom: #( '+' '-' '*' ).
		^ 't4 := (' , self genNumExpr , ' ' , op , ' ' , self genNumExpr
		  , ').' ].
	kind = 'if_branch' ifTrue: [
		| lhs e1 e2 |
		lhs := self chooseFrom: #( 't1' 't2' 'acc' ).
		e1 := self genIntExprAtDepth: 1.
		e2 := self genIntExprAtDepth: 1.
		^ (self genBoolExprAtDepth: 0) , ' ifTrue: [ ' , lhs , ' := ' , e1
		  , ' ] ifFalse: [ ' , lhs , ' := ' , e2 , ' ].' ].
	loopStmt := self
		            genCollectionOrLoopStmt: kind
		            at: idx
		            extraTemps: extraTemps.
	loopStmt ifNotNil: [ ^ loopStmt ].
	^ self genSafeOrSpecialStmt: kind at: idx
]

{ #category : 'generating' }
LLVMDiffFuzzRandomASTGenerator >> generateCaseAt: zeroBasedIndex [

	| nStmts stmts extraTemps allTemps retExpr body d |
	nStmts := self nextIntFrom: 3 to: 8.
	stmts := OrderedCollection new: 8 + nStmts.
	stmts add: 't1 := ' , (self chooseFrom: self class safeInts) , '.'.
	stmts add: 't2 := ' , (self chooseFrom: self class safeInts) , '.'.
	stmts add: 't3 := ' , (self chooseFrom: self class safeInts) , '.'.
	stmts add:
		't4 := ' , (self chooseFrom: #( '0.0' '1.5' '-0.0' '2.25' )) , '.'.
	stmts add: 'acc := 0.'.
	stmts add: 'arr := Array with: ' , (self nextIntFrom: -5 to: 10) printString
		, ' with: ' , (self nextIntFrom: -5 to: 10) printString
		, ' with: ' , (self nextIntFrom: -5 to: 10) printString
		, ' with: ' , (self nextIntFrom: -5 to: 10) printString , '.'.
	stmts add: 'ba := ByteArray with: ' , (self nextIntFrom: 0 to: 255) printString
		, ' with: ' , (self nextIntFrom: 0 to: 255) printString
		, ' with: ' , (self nextIntFrom: 0 to: 255) printString
		, ' with: ' , (self nextIntFrom: 0 to: 255) printString , '.'.
	stmts add: 'dict := Dictionary new. dict at: #k1 put: '
		, (self nextIntFrom: -5 to: 10) printString , '; at: #k2 put: '
		, (self nextIntFrom: -5 to: 10) printString , '; at: #k3 put: '
		, (self nextIntFrom: -5 to: 10) printString , '.'.
	extraTemps := OrderedCollection new.
	0 to: nStmts - 1 do: [ :sIdx |
		stmts add: (self genStmtAt: sIdx extraTemps: extraTemps) ].
	allTemps := tempNames asArray , extraTemps asArray.
	retExpr := '^ { t1. t2. t3. t4. acc. arr. ba. dict }'.
	body := self class
		        formatCaseBodyWithTemps: allTemps
		        statements: stmts
		        returnExpr: retExpr.
	d := Dictionary new.
	d at: #caseId put: (self formatCaseIdForIndex: zeroBasedIndex).
	d at: #category put: 'random_ast'.
	d at: #body put: body.
	d at: #iters put: nil.
	d at: #stackOracleOnly put: false.
	d at: #stmts put: stmts asArray.
	d at: #setupCount put: 8.
	d at: #retExpr put: retExpr.
	d at: #temps put: allTemps.
	d at: #extraMethods put: #().
	^ d
]

{ #category : 'generating' }
LLVMDiffFuzzRandomASTGenerator >> generateCases: countInteger [

	| cases |
	countInteger <= 0 ifTrue: [ ^ #() ].
	cases := Array new: countInteger.
	0 to: countInteger - 1 do: [ :i |
		cases at: i + 1 put: (self generateCaseAt: i) ].
	^ cases
]

{ #category : 'initialization' }
LLVMDiffFuzzRandomASTGenerator >> initializeWithSeed: anInteger [

	seed := anInteger asInteger.
	rngState := seed bitAnd: 16rFFFFFFFFFFFFFFFF.
	rngState = 0 ifTrue: [ rngState := 16r9E3779B97F4A7C15 ].
	tempNames := self class baseTempNames.
	^ self
]

{ #category : 'prng' }
LLVMDiffFuzzRandomASTGenerator >> nextFloat [

	^ (self nextUint64 bitShift: -11) asFloat / 9007199254740992.0
]

{ #category : 'prng' }
LLVMDiffFuzzRandomASTGenerator >> nextIntFrom: lo to: hi [

	^ lo + (self nextUint64 \\ (hi - lo + 1))
]

{ #category : 'prng' }
LLVMDiffFuzzRandomASTGenerator >> nextUint64 [

	| z |
	rngState := (rngState + 16r9E3779B97F4A7C15) bitAnd:
		            16rFFFFFFFFFFFFFFFF.
	z := rngState.
	z := (z bitXor: (z bitShift: -30)) * 16rBF58476D1CE4E5B9 bitAnd:
		     16rFFFFFFFFFFFFFFFF.
	z := (z bitXor: (z bitShift: -27)) * 16r94D049BB133111EB bitAnd:
		     16rFFFFFFFFFFFFFFFF.
	^ (z bitXor: (z bitShift: -31)) bitAnd: 16rFFFFFFFFFFFFFFFF
]

{ #category : 'accessing' }
LLVMDiffFuzzRandomASTGenerator >> seed [

	^ seed
]
