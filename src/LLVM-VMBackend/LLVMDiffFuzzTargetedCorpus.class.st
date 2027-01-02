"
Pure-Smalltalk targeted Spur64 SistaV1 cross-tier differential fuzzing corpus,
porting the 74 high-bug-yield edge-case tests and the Smalltalk batch setup
prelude from the former Python tool `diff_fuzz.py`, plus mixed SmallInteger / Float
comparisons, sends with 7 to 15 arguments and the 16/32/64-bit indexable formats
(`bits_formats`).

Covers read-only/immutability/OOB fast paths, subclasses overriding AOT-compiled
hooks, GC and `becomeForward:` inside AOT/JIT loops, 61-bit `SmallInteger`
overflow boundaries, `SmallFloat64`/`BoxedFloat64` NaN/`-0.0`/denormals,
`thisContext` marriage/divorce, non-local returns and exception unwinding,
polymorphic/megamorphic PICs and `super` sends, `extA`/`extB` >256 literals and
remote temp vectors, dynamic recompilation and bytecode/literal mutation epochs,
Stage 2 `CleanBlockClosure` and fused superinstructions, Stage 3 auto-vectorized
SIMD primitives, Milestone 1 NewSpace/FullGC invalidation, and Item 4 stack-page
and RSB alignment edge cases.
"
Class {
	#name : 'LLVMDiffFuzzTargetedCorpus',
	#superclass : 'Object',
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'building' }
LLVMDiffFuzzTargetedCorpus class >> buildTargetedCases [

	^ self new buildTargetedCases
]

{ #category : 'instance creation' }
LLVMDiffFuzzTargetedCorpus class >> caseWithId: aCaseId category: aCategory body: aBodyString [

	^ self
		  caseWithId: aCaseId
		  category: aCategory
		  body: aBodyString
		  iters: nil
		  stackOracleOnly: false
]

{ #category : 'instance creation' }
LLVMDiffFuzzTargetedCorpus class >> caseWithId: aCaseId category: aCategory body: aBodyString iters: itersOrNil stackOracleOnly: aBoolean [

	| d normBody |
	normBody := (aBodyString trimBoth
		             copyReplaceAll: String crlf
		             with: String lf)
		            copyReplaceAll: String cr
		            with: String lf.
	d := Dictionary new.
	d at: #caseId put: aCaseId.
	d at: #category put: aCategory.
	d at: #body put: normBody.
	d at: #iters put: itersOrNil.
	d at: #stackOracleOnly put: aBoolean.
	d at: #stmts put: nil.
	d at: #setupCount put: 0.
	d at: #retExpr put: nil.
	d at: #temps put: nil.
	d at: #extraMethods put: #().
	^ d
]

{ #category : 'prelude' }
LLVMDiffFuzzTargetedCorpus class >> emitPreludeClassBuildersOn: aStream [

	aStream nextPutAll: '
| mkClass installOn fuzzCls subCls arrCls arrPutCls dictCls assocCls weirdCls dnuCls out inst runOne |
(Smalltalk at: #EpMonitor ifAbsent: [ nil ]) ifNotNil: [ :ep | ep current disable ].
(SourceFiles respondsTo: #close) ifTrue: [ SourceFiles close ].
mkClass := [ :superCls :clsName :slotNames :isVar |
    Smalltalk at: clsName ifAbsent: [
        SystemAnnouncer uniqueInstance suspendAllWhile: [
            | b |
            b := superCls << clsName.
            slotNames isEmpty ifFalse: [ b slots: slotNames ].
            isVar ifTrue: [ b layout: VariableLayout ].
            b package: ''DiffFuzzTemp''.
            b install ] ] ].
installOn := [ :cls :src |
    | m |
    m := cls compiler
        source: src;
        permitUndeclared: false;
        compile.
    cls addSelectorSilently: m selector withMethod: m.
    m ].

fuzzCls := mkClass value: Object value: #DiffFuzzCase value: #(iv1 iv2 iv3) value: false.
subCls := mkClass value: fuzzCls value: #DiffFuzzSub value: #() value: false.
arrCls := mkClass value: Array value: #DiffFuzzArray value: #() value: true.
arrPutCls := mkClass value: Array value: #DiffFuzzArrayPut value: #() value: true.
dictCls := mkClass value: Dictionary value: #DiffFuzzDict value: #() value: false.
assocCls := mkClass value: Association value: #DiffFuzzAssoc value: #() value: false.
weirdCls := mkClass value: Object value: #DiffFuzzWeirdEq value: #() value: false.
dnuCls := mkClass value: Object value: #DiffFuzzDNU value: #() value: false.
'
]

{ #category : 'prelude' }
LLVMDiffFuzzTargetedCorpus class >> emitPreludeHelperMethodsOn: aStream [

	aStream nextPutAll: '
installOn value: arrCls value: ''at: i ^ (super at: i) * 2''.
installOn value: arrPutCls value: ''at: i ^ (super at: i) + 100''.
installOn value: arrPutCls value: ''at: i put: v ^ super at: i put: v + 1''.
installOn value: dictCls value: ''keysAndValuesDo: aBlock ^ super keysAndValuesDo: [ :k :v | aBlock value: k value: v + 100 ]''.
installOn value: assocCls value: ''value ^ super value + 1000''.
installOn value: weirdCls value: ''= other ^ 42''.
installOn value: weirdCls value: ''~= other ^ #notBool''.
installOn value: dnuCls value: ''doesNotUnderstand: aMessage ^ { #dnu. aMessage selector. aMessage arguments }''.

installOn value: fuzzCls value: ''setIvs: a b: b c: c iv1 := a. iv2 := b. iv3 := c''.
installOn value: fuzzCls value: ''getIv1 ^ iv1''.
installOn value: fuzzCls value: ''getIv2 ^ iv2''.
installOn value: fuzzCls value: ''getIv3 ^ iv3''.
installOn value: fuzzCls value: ''retSelf ^ self''.
installOn value: fuzzCls value: ''retTrue ^ true''.
installOn value: fuzzCls value: ''retFalse ^ false''.
installOn value: fuzzCls value: ''retNil ^ nil''.
installOn value: fuzzCls value: ''polyVal ^ 10''.
installOn value: subCls value: ''polyVal ^ 20''.
installOn value: subCls value: ''superVal ^ super polyVal + self polyVal''.
installOn value: fuzzCls value: ''helperSendDyn: a1 a2: a2 a3: a3 a4: a4 a5: a5 a6: a6 ^ a1 + (a2 * 2) + (a3 * 3) + (a4 * 4) + (a5 * 5) + (a6 * 6)''.
#(7 8 9 14 15) do: [ :n |
    | names pat |
    names := (1 to: n) collect: [ :i | ''m'', i printString ].
    pat := '' '' join: (names collect: [ :m | m, '': '', m ]).
    installOn value: fuzzCls value: pat, '' ^ { '', (''. '' join: names), '' }''.
    installOn value: subCls value: pat, '' ^ { #sub. super '', pat, '' }'' ].
installOn value: fuzzCls value: ''helperNlrCollect: arr arr collect: [ :x | x = 3 ifTrue: [ ^ x * 100 ]. x ]. ^ -1''.
installOn value: fuzzCls value: ''helperNlrInject: arr arr inject: 0 into: [ :s :x | x = 4 ifTrue: [ ^ s + 1000 ]. s + x ]. ^ -1''.
installOn value: fuzzCls value: ''helperNlrKvd | d | d := Dictionary new. d at: #a put: 10; at: #b put: 20. d keysAndValuesDo: [ :k :v | v = 20 ifTrue: [ ^ { k. v } ] ]. ^ #none''.
installOn value: fuzzCls value: ''helperNlrAssocDo | d | d := Dictionary new. d at: #a put: 10; at: #b put: 20. d associationsDo: [ :a | a value = 20 ifTrue: [ ^ a key ] ]. ^ #none''.
installOn value: fuzzCls value: ''helperEscapedReturnBlock ^ [ ^ 99 ]''.
installOn value: fuzzCls value: ''helperRecurse: n acc: a ^ n = 0 ifTrue: [ a ] ifFalse: [ self helperRecurse: n - 1 acc: a + 1 ]''.
installOn value: fuzzCls value: ''helperFib: n ^ n < 2 ifTrue: [ 1 ] ifFalse: [ (self helperFib: n - 1) + (self helperFib: n - 2) + 1 ]''.

installOn value: fuzzCls class value: ''installQuiet: src
    | m |
    m := self compiler source: src; compile.
    self addSelectorSilently: m selector withMethod: m.
    ^ m''.
'
]

{ #category : 'prelude' }
LLVMDiffFuzzTargetedCorpus class >> emitPreludeReprAndDigestOn: aStream [

	aStream nextPutAll: '
installOn value: fuzzCls class value: ''fuzzRepr: obj depth: d
    | cls |
    d <= 0 ifTrue: [ ^ ''''<D>'''' ].
    cls := obj class.
    obj isNil ifTrue: [ ^ ''''nil'''' ].
    obj == true ifTrue: [ ^ ''''true'''' ].
    obj == false ifTrue: [ ^ ''''false'''' ].
    (cls == SmallInteger or: [ cls == LargePositiveInteger or: [ cls == LargeNegativeInteger ] ])
        ifTrue: [ ^ cls name, ''''('''', obj printString, '''')'''' ].
    (cls == SmallFloat64 or: [ cls == BoxedFloat64 ]) ifTrue: [
        obj isNaN ifTrue: [ ^ cls name, ''''(NaN)'''' ].
        ^ cls name, ''''('''', (obj at: 1) printStringHex, '''':'''', (obj at: 2) printStringHex, '''')'''' ].
    cls == Character ifTrue: [ ^ ''''Char('''', obj codePoint printString, '''')'''' ].
    (cls == ByteString or: [ cls == WideString or: [ cls == ByteSymbol or: [ cls == WideSymbol ] ] ])
        ifTrue: [ ^ cls name, ''''('''', obj size printString, '''':'''', (obj collect: [ :ch | ch codePoint ] as: Array) printString, '''')'''' ].
    cls == ByteArray ifTrue: [ ^ ''''ByteArray('''', obj asArray printString, '''')'''' ].
    cls == Point ifTrue: [
        ^ ''''Point('''', (self fuzzRepr: obj x depth: d - 1), ''''@'''', (self fuzzRepr: obj y depth: d - 1), '''')'''' ].
    cls == Association ifTrue: [
        ^ ''''Assoc('''', (self fuzzRepr: obj key depth: d - 1), ''''->'''', (self fuzzRepr: obj value depth: d - 1), '''')'''' ].
    (obj isKindOf: Dictionary) ifTrue: [
        | parts |
        parts := OrderedCollection new.
        obj associationsDo: [ :a |
            parts add: (self fuzzRepr: a key depth: d - 1), ''''=>'''', (self fuzzRepr: a value depth: d - 1) ].
        parts sort.
        ^ cls name, ''''{'''', (parts joinUsing: '''',''''), ''''}'''' ].
    (obj isKindOf: Set) ifTrue: [
        | parts |
        parts := (obj asArray collect: [ :e | self fuzzRepr: e depth: d - 1 ]) sorted.
        ^ cls name, ''''{'''', (parts joinUsing: '''',''''), ''''}'''' ].
    (obj isKindOf: SequenceableCollection) ifTrue: [
        | lim parts |
        lim := obj size min: 64.
        parts := (1 to: lim) collect: [ :i | self fuzzRepr: (obj at: i) depth: d - 1 ].
        ^ cls name, ''''['''', obj size printString, '''':'''', (parts joinUsing: '''',''''), '''']'''' ].
    ^ cls name''.

installOn value: fuzzCls class value: ''methodDigest: aMethod
    | h mixStr |
    h := 2166136261.
    mixStr := [ :s |
        1 to: s size do: [ :j |
            h := ((h bitXor: (s byteAt: j)) * 16777619) bitAnd: 16rFFFFFFFF ] ].
    aMethod initialPC to: aMethod endPC do: [ :pc |
        h := ((h bitXor: (aMethod at: pc)) * 16777619) bitAnd: 16rFFFFFFFF ].
    1 to: aMethod numLiterals - 2 do: [ :i |
        | lit |
        lit := aMethod literalAt: i.
        mixStr value: lit class name.
        (lit isInteger or: [ lit isString ])
            ifTrue: [ mixStr value: lit printString ]
            ifFalse: [
                lit isFloat ifTrue: [
                    mixStr value: (lit isNaN ifTrue: [ ''''NaN'''' ] ifFalse: [ (lit at: 1) printStringHex, (lit at: 2) printStringHex ]) ] ] ].
    ^ h printStringBase: 16''.
'
]

{ #category : 'prelude' }
LLVMDiffFuzzTargetedCorpus class >> pharoSetupPrelude [

	| p1 p2 p3 |
	p1 := String streamContents: [ :s | self emitPreludeClassBuildersOn: s ].
	p2 := String streamContents: [ :s | self emitPreludeHelperMethodsOn: s ].
	p3 := String streamContents: [ :s | self emitPreludeReprAndDigestOn: s ].
	^ ({ p1. p2. p3 } collect: [ :part |
		   (part copyReplaceAll: String crlf with: String lf)
			   copyReplaceAll: String cr
			   with: String lf ]) joinUsing: ''
]

{ #category : 'cases - categories' }
LLVMDiffFuzzTargetedCorpus >> addAotCoreAndMiscCasesTo: cases [

	self
		addCaseId: 't41_aot_point_at_and_collection_mix'
		category: 'aot_core'
		body: '
        | pts sum d col |
        pts := (1 to: 20) collect: [ :i | i @ (i * 2) ].
        sum := pts inject: 0 into: [ :acc :pt | acc + pt x + pt y ].
        d := Dictionary new.
        1 to: 15 do: [ :i | d at: (''k'', i printString) put: i * i ].
        col := OrderedCollection new.
        d keysAndValuesDo: [ :k :v | col add: v ].
        ^ { sum. (col inject: 0 into: [ :a :b | a + b ]). ((10 @ 20) + (3 @ 4)) }'
		to: cases.
	self
		addCaseId: 't42_string_prim_fastpaths'
		category: 'aot_core'
		body: '
        | s1 s2 s3 idx cmp |
        s1 := ''abcdefghij'' copy.
        s2 := ''abcdxyz'' copy.
        s3 := ''0123456789'' copy.
        s3 replaceFrom: 3 to: 6 with: s1 startingAt: 2.
        idx := s1 indexOf: $f startingAt: 1.
        cmp := s1 < s2.
        ^ { s3. idx. cmp. s1 = ''abcdefghij''. (s1 beginsWith: ''abcd''). (s1 endsWith: ''hij'') }'
		to: cases.
	self
		addCaseId: 't43_resumed_exception_in_aot_loops'
		category: 'exceptions_nlr'
		body: '
        | col inj |
        col := [
            (1 to: 10) collect: [ :x |
                x = 5 ifTrue: [ (Notification signal: ''c'') + x ] ifFalse: [ x * 2 ] ]
        ] on: Notification do: [ :ex | ex resume: 100 ].
        inj := [
            #(1 2 3 4 5 6) inject: 0 into: [ :acc :x |
                x = 4 ifTrue: [ acc + (Notification signal: ''i'') ] ifFalse: [ acc + x ] ]
        ] on: Notification do: [ :ex | ex resume: 1000 ].
        ^ { col. inj }'
		to: cases.
	self
		addCaseId: 't44_heavy_largeinteger_arith'
		category: 'largeint'
		body: '
        | f50 f30 q r g sh |
        f50 := 50 factorial.
        f30 := 30 factorial.
        q := f50 // f30.
        r := f50 \\ (f30 + 7).
        g := (f50 + f30) gcd: (f30 * 1234567).
        sh := ((f30 bitShift: 70) bitShift: -35) bitXor: (f30 bitAnd: 16rFFFFFFFFFFFFFFFF).
        ^ { f50. q. r. g. sh. (f50 quo: (f30 negated)). (f50 rem: (f30 negated)) }'
		iters: 20
		to: cases.
	self
		addCaseId: 't45_string_hash_consistency'
		category: 'string_hash'
		body: '
        | strs |
        strs := { ''''. ''a''. ''ab''. ''abc''. ''abcdefgh''. ''The quick brown fox jumps over the lazy dog''. #hello. #foo:bar:baz: }.
        ^ strs collect: [ :s | s hash ]'
		to: cases.
	self
		addCaseId: 't46_float_print_read_roundtrip'
		category: 'float_mixed'
		body: '
        | fs |
        fs := { 0.0. -0.0. 1.0. -1.5. 3.141592653589793. 1.0e20. 1.0e-20. Float fminDenormalized }.
        ^ fs collect: [ :f |
            | ps |
            ps := f printString.
            { ps. (Float readFrom: ps readStream) } ]'
		iters: 20
		to: cases.
	self
		addCaseId: 't47_valueWithin_interrupt_in_aot_loop'
		category: 'quick_prims_interrupts'
		body: '
        | hit |
        hit := [
            | s |
            s := 0.
            1 to: 50000000 do: [ :i | s := s + i ].
            #finished
        ] valueWithin: 15 milliSeconds onTimeout: [ #timedOut ].
        ^ hit'
		iters: 2
		to: cases
]

{ #category : 'cases - categories' }
LLVMDiffFuzzTargetedCorpus >> addAotSubclassCasesTo: cases [

	self
		addCaseId: 't06_subclass_array_override'
		category: 'aot_subclass'
		body: '
        | a col sum |
        a := DiffFuzzArray with: 10 with: 20 with: 30.
        col := a collect: [ :x | x + 1 ].
        sum := 0.
        a do: [ :x | sum := sum + x ].
        ^ { a size. col. sum }'
		to: cases.
	self
		addCaseId: 't06b_subclass_array_super_at_and_atput'
		category: 'aot_subclass'
		body: '
        | a sum |
        a := DiffFuzzArrayPut new: 4.
        1 to: 4 do: [ :i | a basicAt: i put: i * 10 ].
        sum := 0.
        1 to: 8 do: [ :round |
            1 to: 4 do: [ :i |
                a at: i put: (a at: i) + round.
                sum := sum + (a at: i) ] ].
        ^ { sum. a at: 1. a at: 4. a basicAt: 1. a basicAt: 4 }'
		iters: 30
		to: cases.
	self
		addCaseId: 't07_subclass_dict_custom_assoc'
		category: 'aot_subclass'
		body: '
        | d s1 s2 ks |
        d := Dictionary new.
        d add: (DiffFuzzAssoc key: #a value: 10).
        d add: (DiffFuzzAssoc key: #b value: 20).
        s1 := 0.
        d keysAndValuesDo: [ :k :v | s1 := s1 + v ].
        s2 := 0.
        d associationsDo: [ :a | s2 := s2 + a value ].
        ks := OrderedCollection new.
        d keysAndValuesDo: [ :k :v | ks add: { k. v } ].
        ^ { s1. s2. ks asArray }'
		to: cases.
	self
		addCaseId: 't08_subclass_dict_override_do'
		category: 'aot_subclass'
		body: '
        | d sum |
        d := DiffFuzzDict new.
        d at: #x put: 7; at: #y put: 11.
        sum := 0.
        d keysAndValuesDo: [ :k :v | sum := sum + v ].
        ^ { sum. d size }'
		to: cases
]

{ #category : 'cases - categories' }
LLVMDiffFuzzTargetedCorpus >> addBitsFormatsCasesTo: cases [
	"at:, at:put:, basicAt: and basicAt:put: on the 64-, 32- and 16-bit indexable formats
	 (9, 10-11, 12-15), which the prim 60/61 stubs handle inline."

	self
		addCaseId: 't74_bits_formats_at_atput'
		category: 'bits_formats'
		body: '
        | out try put bput get bget values large |
        out := OrderedCollection new.
        put := [ :r :i :v | r at: i put: v ].
        bput := [ :r :i :v | r basicAt: i put: v ].
        get := [ :r :i | r at: i ].
        bget := [ :r :i | r basicAt: i ].
        try := [ :blk | [ blk value ] on: Error do: [ :e | e class name ] ].
        large := LargePositiveInteger new: 8.
        large basicAt: 1 put: 77.
        values := OrderedCollection new.
        values add: 0; add: 1; add: 255; add: 256; add: 65535; add: 65536.
        values add: 16r7FFFFFFF; add: 16r80000000; add: 16rFFFFFFFF; add: 16r100000000.
        values add: SmallInteger maxVal; add: SmallInteger maxVal + 1; add: 16rFFFFFFFFFFFFFFFF; add: 16r10000000000000000.
        values add: -1; add: SmallInteger minVal; add: SmallInteger minVal - 1; add: large.
        values add: 1.0; add: $a; add: (Character value: 16r1F600); add: nil.
        { WordArray. Bitmap. DoubleByteArray. DoubleWordArray } do: [ :c |
            1 to: 5 do: [ :n |
                | r |
                r := c new: n.
                out add: r basicSize.
                values do: [ :v |
                    out add: (try value: [ put value: r value: n value: v ]); add: (try value: [ get value: r value: n ]).
                    out add: (try value: [ bput value: r value: 1 value: v ]); add: (try value: [ bget value: r value: 1 ]) ].
                { 0. -1. n + 1. n + 2. n + 4. 1.0. nil. SmallInteger maxVal. SmallInteger minVal. SmallInteger maxVal + 1 } do: [ :i |
                    out add: (try value: [ put value: r value: i value: 9 ]); add: (try value: [ bput value: r value: i value: 9 ]).
                    out add: (try value: [ get value: r value: i ]); add: (try value: [ bget value: r value: i ]) ].
                1 to: n do: [ :i | out add: (bget value: r value: i) ] ] ].
        ^ out asArray'
		iters: 12
		to: cases.
	self
		addCaseId: 't75_bits_formats_wide_readonly_forwarded'
		category: 'bits_formats'
		body: '
        | out try bput bget ws ia sum |
        out := OrderedCollection new.
        bput := [ :r :i :v | r basicAt: i put: v ].
        bget := [ :r :i | r basicAt: i ].
        try := [ :blk | [ blk value ] on: Error do: [ :e | e class name ] ].
        ws := WideString new: 3.
        #(1 2 3 4) do: [ :i |
            out add: (try value: [ bput value: ws value: i value: 16r1F600 + i ]).
            out add: (try value: [ ws at: i put: (Character value: 16r1F680 + i) ]).
            out add: (try value: [ ws at: i put: 65 ]).
            out add: (try value: [ bput value: ws value: i value: $a ]).
            out add: (try value: [ (ws at: i) codePoint ]) ].
        ia := IntegerArray new: 3.
        #(0 1 -1 16r7FFFFFFF -16r80000000) do: [ :v |
            out add: (ia at: 3 put: v); add: (ia at: 3); add: (bget value: ia value: 3).
            out add: (try value: [ bput value: ia value: 2 value: v ]); add: (ia at: 2) ].
        { WordArray. DoubleByteArray. DoubleWordArray. IntegerArray } do: [ :c |
            | r s holder |
            r := c new: 5.
            r beReadOnlyObject.
            out add: (try value: [ bput value: r value: 2 value: 7 ]); add: (bget value: r value: 2).
            r beWritableObject.
            out add: (bput value: r value: 2 value: 7); add: (bget value: r value: 2).
            s := c new: 2.
            holder := Array with: r with: r.
            r becomeForward: s.
            out add: (bput value: (holder at: 1) value: 2 value: 8).
            out add: (try value: [ bput value: (holder at: 2) value: 5 value: 9 ]).
            out add: (bget value: s value: 2).
            r := c new: 700.
            1 to: 700 do: [ :i | bput value: r value: i value: i * 31 ].
            sum := 0.
            1 to: 700 do: [ :i | sum := sum + (bget value: r value: i) ].
            out add: sum; add: (try value: [ bput value: r value: 701 value: 1 ]) ].
        ^ out asArray'
		iters: 20
		to: cases.
	self
		addCaseId: 't76_int32_class_learned_and_redefined'
		category: 'bits_formats'
		body: '
        | out try put get ia oldAt oldPut sub run |
        out := OrderedCollection new.
        put := [ :r :i :v | r at: i put: v ].
        get := [ :r :i | r at: i ].
        try := [ :blk | [ blk value ] on: Error do: [ :e | e class name ] ].
        ia := IntegerArray new: 5.
        run := [ :r |
            | sum |
            sum := 0.
            1 to: 200 do: [ :k | put value: r value: k \\ 5 + 1 value: k * -10000000. sum := sum + (get value: r value: k \\ 5 + 1) ].
            #(0 -1 6 7) do: [ :i | out add: (try value: [ put value: r value: i value: 3 ]); add: (try value: [ get value: r value: i ]) ].
            #(1.5 nil $a) do: [ :v | out add: (try value: [ put value: r value: 5 value: v ]); add: (try value: [ get value: r value: v ]) ].
            out add: (put value: r value: 5 value: 16r7FFFFFFF); add: (get value: r value: 5).
            out add: (put value: r value: 5 value: -16r80000000); add: (get value: r value: 5).
            r beReadOnlyObject.
            out add: (try value: [ put value: r value: 1 value: 3 ]); add: (get value: r value: 1).
            r beWritableObject.
            out add: sum ].
        run value: ia.
        "another class with the same primitives, then the first one again"
        sub := IntegerArray newAnonymousSubclass.
        run value: (sub new: 5).
        run value: ia.
        Smalltalk garbageCollect.
        run value: ia.
        "redefining the methods must be seen at once, and so must restoring them"
        oldAt := IntegerArray >> #at:.
        oldPut := IntegerArray >> #at:put:.
        [
            IntegerArray addSelector: #at: withMethod: (IntegerArray compiler compile: ''at: i ^ #redefined -> i'').
            out add: (get value: ia value: 2) value.
            IntegerArray addSelector: #at:put: withMethod: (IntegerArray compiler compile: ''at: i put: v ^ #put -> v'').
            out add: (put value: ia value: 2 value: 5) value ]
                ensure: [
                    IntegerArray addSelector: #at: withMethod: oldAt.
                    IntegerArray addSelector: #at:put: withMethod: oldPut ].
        out add: (put value: ia value: 2 value: 5); add: (get value: ia value: 2).
        run value: ia.
        ^ out asArray'
		iters: 6
		to: cases
]

{ #category : 'private' }
LLVMDiffFuzzTargetedCorpus >> addCaseId: aCaseId category: aCategory body: aBodyString iters: itersOrNil stackOracleOnly: aBoolean to: cases [

	cases add: (self class
			 caseWithId: aCaseId
			 category: aCategory
			 body: aBodyString
			 iters: itersOrNil
			 stackOracleOnly: aBoolean)
]

{ #category : 'private' }
LLVMDiffFuzzTargetedCorpus >> addCaseId: aCaseId category: aCategory body: aBodyString iters: itersOrNil to: cases [

	self
		addCaseId: aCaseId
		category: aCategory
		body: aBodyString
		iters: itersOrNil
		stackOracleOnly: false
		to: cases
]

{ #category : 'private' }
LLVMDiffFuzzTargetedCorpus >> addCaseId: aCaseId category: aCategory body: aBodyString to: cases [

	self
		addCaseId: aCaseId
		category: aCategory
		body: aBodyString
		iters: nil
		stackOracleOnly: false
		to: cases
]

{ #category : 'cases - categories' }
LLVMDiffFuzzTargetedCorpus >> addDynamicCodeCasesTo: cases [

	self
		addCaseId: 't36_dynamic_method_recompile_epoch'
		category: 'dynamic_code'
		body: '
        | r1 r2 r3 |
        DiffFuzzCase installQuiet: ''dynTarget ^ 111''.
        r1 := 0.
        25 timesRepeat: [ r1 := r1 + self dynTarget ].
        DiffFuzzCase installQuiet: ''dynTarget ^ 222''.
        r2 := 0.
        25 timesRepeat: [ r2 := r2 + self dynTarget ].
        DiffFuzzCase installQuiet: ''dynTarget ^ 333''.
        r3 := self dynTarget.
        ^ { r1. r2. r3 }'
		iters: 5
		to: cases.
	self
		addCaseId: 't37_dynamic_literal_at_put_epoch'
		category: 'dynamic_code'
		body: '
        | m r1 r2 |
        DiffFuzzCase installQuiet: ''dynLitTarget ^ 1000000000000''.
        r1 := 0.
        25 timesRepeat: [ r1 := r1 + self dynLitTarget ].
        m := DiffFuzzCase >> #dynLitTarget.
        m literalAt: 1 put: 2000000000000.
        r2 := 0.
        25 timesRepeat: [ r2 := r2 + self dynLitTarget ].
        ^ { r1. r2 }'
		iters: 5
		stackOracleOnly: true
		to: cases.
	self
		addCaseId: 't37b_dynamic_bytecode_at_put_epoch'
		category: 'dynamic_code'
		body: '
        | m r1 r2 pc |
        DiffFuzzCase installQuiet: ''dynBcTarget ^ 0 + 10''.
        r1 := 0.
        25 timesRepeat: [ r1 := r1 + self dynBcTarget ].
        m := DiffFuzzCase >> #dynBcTarget.
        "Patch SistaV1 pushConstantZero (80) -> pushConstantOne (81) in-place"
        pc := m initialPC.
        [ pc <= m endPC and: [ (m at: pc) ~= 80 ] ] whileTrue: [ pc := pc + 1 ].
        (pc <= m endPC and: [ (m at: pc) = 80 ]) ifTrue: [ m at: pc put: 81 ].
        r2 := 0.
        25 timesRepeat: [ r2 := r2 + self dynBcTarget ].
        ^ { r1. r2 }'
		iters: 5
		stackOracleOnly: true
		to: cases.
	self
		addCaseId: 't38_hybrid_recursive_fib_tierup'
		category: 'dynamic_code'
		body: '^ self helperFib: 18'
		iters: 25
		to: cases
]

{ #category : 'cases - categories' }
LLVMDiffFuzzTargetedCorpus >> addExceptionsNlrCasesTo: cases [

	self
		addCaseId: 't23_nlr_from_aot_todo'
		category: 'exceptions_nlr'
		body: '
        | s |
        s := 0.
        1 to: 50 do: [ :i |
            s := s + i.
            i = 17 ifTrue: [ ^ { #early. i. s } ] ].
        ^ { #late. s }'
		to: cases.
	self
		addCaseId: 't24_nlr_from_aot_collect_inject_dict'
		category: 'exceptions_nlr'
		body: '
        | r1 r2 r3 r4 |
        r1 := self helperNlrCollect: #(1 2 3 4 5).
        r2 := self helperNlrInject: #(1 2 3 4 5).
        r3 := self helperNlrKvd.
        r4 := self helperNlrAssocDo.
        ^ { r1. r2. r3. r4 }'
		to: cases.
	self
		addCaseId: 't25_ensure_ifCurtailed_unwind_order'
		category: 'exceptions_nlr'
		body: '
        | log res |
        log := OrderedCollection new.
        res := [
            [
                log add: #body.
                [
                    log add: #inner.
                    ZeroDivide signal
                ] ifCurtailed: [ log add: #curtailed ]
            ] ensure: [ log add: #ensure1 ]
        ] on: ZeroDivide do: [ :ex | log add: #caught. ex return: #recovered ].
        ^ { res. log asArray }'
		to: cases.
	self
		addCaseId: 't26_exception_resume_pass_retry'
		category: 'exceptions_nlr'
		body: '
        | log r1 r2 tries |
        log := OrderedCollection new.
        r1 := [
            [
                | v |
                v := Notification signal: ''hi''.
                log add: v.
                v + 1
            ] on: Notification do: [ :ex | log add: #inner. ex pass ]
        ] on: Notification do: [ :ex | log add: #outer. ex resume: 41 ].
        tries := 0.
        r2 := [
            tries := tries + 1.
            tries < 3 ifTrue: [ ZeroDivide signal ].
            tries * 10
        ] on: ZeroDivide do: [ :ex | ex retry ].
        ^ { r1. r2. log asArray }'
		to: cases.
	self
		addCaseId: 't27_block_cannot_return'
		category: 'exceptions_nlr'
		body: '
        | blk |
        blk := self helperEscapedReturnBlock.
        ^ [ blk value ] on: Error do: [ :e | e class name ]'
		to: cases.
	self
		addCaseId: 't28_deep_recursion_stack_pages'
		category: 'exceptions_nlr'
		body: '^ self helperRecurse: 2200 acc: 0'
		iters: 10
		to: cases
]

{ #category : 'cases - categories' }
LLVMDiffFuzzTargetedCorpus >> addExtRemoteClosuresCasesTo: cases [

	self
		addCaseId: 't32_extB_large_neg_pos_ints_in_closures'
		category: 'ext_remote_closures'
		body: '
        | b1 b2 b3 s |
        b1 := [ :x | x + -1000000 + 2000000 - -5000000000 ].
        b2 := [ :x | x - 16r123456789A + -16r76543210F ].
        s := 0.
        1 to: 10 do: [ :i | s := s + (b1 value: i) + (b2 value: i) ].
        b3 := [ :a :b | a + b + -999999999999 ].
        ^ { s. (b3 value: 100 value: 200) }'
		to: cases.
	self
		addCaseId: 't33_remote_temp_251_252_253_93_94'
		category: 'ext_remote_closures'
		body: '
        | a b c f1 f2 f3 r1 r2 r3 |
        a := 0.
        b := 10.
        c := 100.
        "Pattern (252, 94): store remote temp and return top"
        f1 := [ :x | a := a + x ].
        "Pattern (253, 93): popStore remote temp and return nil"
        f2 := [ :x | b := b + x. nil ].
        "Nested closure mutating shared remote vector"
        f3 := [ :x | [ :y | c := c + x + y. c ] value: x * 2 ].
        r1 := (1 to: 10) collect: f1.
        1 to: 10 do: f2.
        r2 := (1 to: 5) collect: f3.
        "Remote temp with store followed by another op in AOT to:do:"
        1 to: 10 do: [ :i | a := a + i. b := b - 1 ].
        r3 := (1 to: 10) inject: 0 into: [ :acc :x | acc + x ].
        ^ { a. b. c. r1. r2. r3 }'
		to: cases.
	self
		addCaseId: 't34_extA_over_256_literals'
		category: 'ext_remote_closures'
		body: self bodyForT34ExtAOver256Literals
		iters: 25
		to: cases.
	self
		addCaseId: 't34b_extA_over_256_literals_full_closure'
		category: 'ext_remote_closures'
		body: self bodyForT34bExtAOver256LiteralsFullClosure
		iters: 25
		to: cases.
	self
		addCaseId: 't35_long_forward_backward_jumps'
		category: 'ext_remote_closures'
		body: self bodyForT35LongForwardBackwardJumps
		iters: 25
		to: cases
]

{ #category : 'cases - categories' }
LLVMDiffFuzzTargetedCorpus >> addFloatMixedCasesTo: cases [

	self
		addCaseId: 't17_float_specials_and_boxing'
		category: 'float_mixed'
		body: '
        | nz pz nan inf ninf denorm r |
        pz := 0.0.
        nz := -0.0.
        nan := Float nan.
        inf := Float infinity.
        ninf := Float negativeInfinity.
        denorm := Float fminDenormalized.
        r := OrderedCollection new.
        r add: pz; add: nz; add: (pz = nz); add: (pz == nz); add: (1.0 / nz); add: (1.0 / pz).
        r add: nan; add: (nan = nan); add: (nan ~= nan); add: (nan < 1.0); add: (nan <= 1.0); add: (nan > 1.0); add: (nan >= 1.0).
        r add: (inf + 1); add: (inf - inf); add: (ninf < inf); add: (inf = inf).
        r add: denorm; add: (denorm * 2.0); add: (denorm + 0.0); add: (denorm class name).
        r add: (1.0e300 * 1.0e10); add: (1.0e-300 * 1.0e-20).
        ^ r asArray'
		to: cases.
	self
		addCaseId: 't18_mixed_smi_float_fused_branches'
		category: 'float_mixed'
		body: '
        | vals out |
        vals := { 0. 1. -1. 0.0. -0.0. 1.0. 1.5. Float nan. Float infinity. Float fminDenormalized }.
        out := OrderedCollection new.
        vals do: [ :a |
            vals do: [ :b |
                | c1 c2 c3 c4 |
                c1 := (a < b) ifTrue: [ 1 ] ifFalse: [ 0 ].
                c2 := (a <= b) ifTrue: [ 2 ] ifFalse: [ 0 ].
                c3 := (a = b) ifTrue: [ 4 ] ifFalse: [ 0 ].
                c4 := (a ~= b) ifTrue: [ 8 ] ifFalse: [ 0 ].
                out add: (c1 + c2 + c3 + c4) ] ].
        ^ out asArray'
		iters: 25
		to: cases.
	self
		addCaseId: 't18b_mixed_smi_float_all_compare_shapes'
		category: 'float_mixed'
		body: '
        | vals out |
        vals := { 0. 1. -1. 2. 100. SmallInteger maxVal. SmallInteger minVal. (1 bitShift: 53) - 1. (1 bitShift: 53) negated.
            0.0. -0.0. 1.0. 1.5. -1.0. 99.5. 1.0e300. -1.0e300. Float fminDenormalized. Float nan. Float infinity. Float negativeInfinity. 1/2 }.
        out := OrderedCollection new.
        vals do: [ :a |
            | bits |
            bits := 0.
            a < 0 ifTrue: [ bits := bits + 1 ].
            a <= 0 ifTrue: [ bits := bits + 2 ].
            a > 0 ifTrue: [ bits := bits + 4 ].
            a >= 0 ifTrue: [ bits := bits + 8 ].
            a = 0 ifTrue: [ bits := bits + 16 ].
            a ~= 0 ifTrue: [ bits := bits + 32 ].
            a < 1 ifTrue: [ bits := bits + 64 ].
            a <= 1 ifTrue: [ bits := bits + 128 ].
            a > 1 ifTrue: [ bits := bits + 256 ].
            a >= 1 ifTrue: [ bits := bits + 512 ].
            a = 1 ifTrue: [ bits := bits + 1024 ].
            a ~= 1 ifTrue: [ bits := bits + 2048 ].
            a < -1 ifTrue: [ bits := bits + 4096 ].
            a <= -1 ifTrue: [ bits := bits + 8192 ].
            a > -1 ifTrue: [ bits := bits + 16384 ].
            a >= -1 ifTrue: [ bits := bits + 32768 ].
            a = -1 ifTrue: [ bits := bits + 65536 ].
            a ~= -1 ifTrue: [ bits := bits + 131072 ].
            a < 100 ifTrue: [ bits := bits + 262144 ].
            a <= 100 ifTrue: [ bits := bits + 524288 ].
            a > 100 ifTrue: [ bits := bits + 1048576 ].
            a >= 100 ifTrue: [ bits := bits + 2097152 ].
            a = 100 ifTrue: [ bits := bits + 4194304 ].
            a ~= 100 ifTrue: [ bits := bits + 8388608 ].
            out add: bits.
            vals do: [ :b |
                | t v |
                t := b.
                v := 0.
                a < b ifTrue: [ v := v + 1 ].
                a <= b ifTrue: [ v := v + 2 ].
                a > b ifTrue: [ v := v + 4 ].
                a >= b ifTrue: [ v := v + 8 ].
                a = b ifTrue: [ v := v + 16 ].
                a ~= b ifTrue: [ v := v + 32 ].
                a < t ifFalse: [ v := v + 64 ].
                a <= t ifFalse: [ v := v + 128 ].
                a > t ifFalse: [ v := v + 256 ].
                a >= t ifFalse: [ v := v + 512 ].
                a = t ifFalse: [ v := v + 1024 ].
                a ~= t ifFalse: [ v := v + 2048 ].
                (a < b) == true ifTrue: [ v := v + 4096 ].
                (a <= b) == true ifTrue: [ v := v + 8192 ].
                (a > b) == true ifTrue: [ v := v + 16384 ].
                (a >= b) == true ifTrue: [ v := v + 32768 ].
                (a = b) == true ifTrue: [ v := v + 65536 ].
                (a ~= b) == true ifTrue: [ v := v + 131072 ].
                out add: v ] ].
        ^ out asArray'
		iters: 20
		to: cases.
	self
		addCaseId: 't18c_mixed_compare_beyond_exact_doubles'
		category: 'float_mixed'
		body: '
        | vals out |
        vals := { (1 bitShift: 53) - 1. 1 bitShift: 53. (1 bitShift: 53) + 1. ((1 bitShift: 53) + 1) negated. (1 bitShift: 54) + 1.
            SmallInteger maxVal. SmallInteger minVal. SmallInteger maxVal - 1. 1 bitShift: 60.
            (1 bitShift: 53) asFloat. (1 bitShift: 53) asFloat negated. (1 bitShift: 54) asFloat. 2.0 raisedTo: 60. (2.0 raisedTo: 60) negated. 9007199254740994.0. Float nan }.
        out := OrderedCollection new.
        vals do: [ :a |
            | bits |
            bits := 0.
            a < 9007199254740993 ifTrue: [ bits := bits + 1 ].
            a <= 9007199254740993 ifTrue: [ bits := bits + 2 ].
            a > 9007199254740993 ifTrue: [ bits := bits + 4 ].
            a >= 9007199254740993 ifTrue: [ bits := bits + 8 ].
            a = 9007199254740993 ifTrue: [ bits := bits + 16 ].
            a ~= 9007199254740993 ifTrue: [ bits := bits + 32 ].
            a < -9007199254740993 ifTrue: [ bits := bits + 64 ].
            a <= -9007199254740993 ifTrue: [ bits := bits + 128 ].
            a > -9007199254740993 ifTrue: [ bits := bits + 256 ].
            a >= -9007199254740993 ifTrue: [ bits := bits + 512 ].
            a = -9007199254740993 ifTrue: [ bits := bits + 1024 ].
            a ~= -9007199254740993 ifTrue: [ bits := bits + 2048 ].
            out add: bits.
            vals do: [ :b |
                | t v |
                t := b.
                v := 0.
                a < b ifTrue: [ v := v + 1 ].
                a <= b ifTrue: [ v := v + 2 ].
                a > b ifTrue: [ v := v + 4 ].
                a >= b ifTrue: [ v := v + 8 ].
                a = b ifTrue: [ v := v + 16 ].
                a ~= b ifTrue: [ v := v + 32 ].
                a < t ifFalse: [ v := v + 64 ].
                a <= t ifFalse: [ v := v + 128 ].
                a > t ifFalse: [ v := v + 256 ].
                a >= t ifFalse: [ v := v + 512 ].
                a = t ifFalse: [ v := v + 1024 ].
                a ~= t ifFalse: [ v := v + 2048 ].
                (a < b) == true ifTrue: [ v := v + 4096 ].
                (a <= b) == true ifTrue: [ v := v + 8192 ].
                (a > b) == true ifTrue: [ v := v + 16384 ].
                (a >= b) == true ifTrue: [ v := v + 32768 ].
                (a = b) == true ifTrue: [ v := v + 65536 ].
                (a ~= b) == true ifTrue: [ v := v + 131072 ].
                out add: v ] ].
        ^ out asArray'
		iters: 20
		stackOracleOnly: true
		to: cases.
	self
		addCaseId: 't19_non_boolean_eq_mustBeBoolean'
		category: 'float_mixed'
		body: '
        | o r1 r2 |
        o := DiffFuzzWeirdEq new.
        r1 := [ (o = 1) ifTrue: [ #yes ] ifFalse: [ #no ] ] on: Error do: [ :e | e class name ].
        r2 := [ (o ~= 1) ifTrue: [ #yes ] ifFalse: [ #no ] ] on: Error do: [ :e | e class name ].
        ^ { r1. r2. (o = 1). (o ~= 1) }'
		to: cases
]

{ #category : 'cases - categories' }
LLVMDiffFuzzTargetedCorpus >> addItem4CasesTo: cases [

	self
		addCaseId: 't66_item4_perform_with_args_0_to_4_and_edges'
		category: 'item4'
		body: '
        | out arr e1 e2 e3 e4 |
        out := OrderedCollection new.
        arr := { 10. 20. 30. 40 }.
        out add: (arr perform: #size withArguments: #()).
        out add: (arr perform: #at: withArguments: #(2)).
        out add: (arr perform: #at:put: withArguments: #(3 99)).
        out add: (arr at: 3).
        out add: (arr perform: #copyFrom:to: withArguments: #(2 4)).
        out add: (''hello world'' perform: #copyReplaceFrom:to:with: withArguments: #(7 11 ''pharo'')).
        out add: (ByteString new: 5; yourself).
        out add: (arr perform: #perform:withArguments: withArguments: { #at:. #(4) }).
        out add: (123 perform: #yourself withArguments: #()).
        out add: (10 perform: #+ withArguments: #(32)).
        e1 := [ arr perform: #at: withArguments: #() ] on: Error do: [ :ex | ex class name ].
        e2 := [ arr perform: #size withArguments: #(1) ] on: Error do: [ :ex | ex class name ].
        e3 := [ arr perform: #size withArguments: 123 ] on: Error do: [ :ex | ex class name ].
        e4 := [ arr perform: #at: withArguments: #(999) ] on: Error do: [ :ex | ex class name ].
        out add: e1; add: e2; add: e3; add: e4.
        ^ out asArray'
		iters: 25
		to: cases.
	self
		addCaseId: 't67_item4_mega_send_context_guard_and_become'
		category: 'item4'
		body: '
        | objs out ctx |
        ctx := thisContext.
        objs := { 1. $a. 1.5. ''abc''. #sym. #(1 2). (1 -> 2). (3 @ 4). (OrderedCollection with: 7). ctx }.
        out := OrderedCollection new.
        objs do: [ :o |
            out add: o class name.
            out add: (o = o) ].
        out add: (ctx sender class name).
        out add: (ctx pc isInteger).
        out add: (ctx stackPtr >= 0).
        ^ out asArray'
		iters: 25
		to: cases.
	self
		addCaseId: 't68_item4_send_super_pic_0_1_2_and_forwarded'
		category: 'item4'
		body: '
        | a b out |
        out := OrderedCollection new.
        a := OrderedCollection with: 1 with: 2.
        b := OrderedCollection with: 3 with: 4.
        out add: (a copy size).
        out add: (a = b).
        out add: (a printString).
        a becomeForward: (OrderedCollection with: 9 with: 8 with: 7).
        out add: (a size); add: (a printString).
        ^ out asArray'
		iters: 20
		to: cases.
	self
		addCaseId: 't69_item4_marry_fcl_odd_even_depth_and_ctx_ivar'
		category: 'item4'
		body: '
        | makeDepth r1 r2 r3 |
        makeDepth := nil.
        makeDepth := [ :d |
            d <= 0
                ifTrue: [
                    | c1 c2 b |
                    c1 := thisContext.
                    b := [ :k | k + c1 stackPtr - c1 stackPtr + (c1 pc isInteger ifTrue: [ 1 ] ifFalse: [ 0 ]) ].
                    c2 := b value: 41.
                    c2 ]
                ifFalse: [ (makeDepth value: d - 1) + 1 ] ].
        r1 := makeDepth value: 3.
        r2 := makeDepth value: 4.
        r3 := makeDepth value: 5.
        ^ { r1. r2. r3 }'
		iters: 25
		to: cases.
	self
		addCaseId: 't70_item4_deep_stack_page_return_and_nlr'
		category: 'item4'
		body: '
        | rec nlrTest r1 r2 r3 |
        rec := nil.
        rec := [ :n |
            n <= 0
                ifTrue: [ 1 ]
                ifFalse: [ (rec value: n - 1) + (n bitAnd: 3) ] ].
        r1 := rec value: 65.
        nlrTest := [ :limit |
            | acc |
            acc := 0.
            1 to: 80 do: [ :i |
                acc := acc + i.
                i = limit ifTrue: [ ^ { r1. acc. i } ] ].
            acc ].
        r2 := [
            | escaped |
            escaped := [ [ ^ 777 ] ] value.
            escaped ] value.
        r3 := [ r2 value ] on: Error do: [ :ex | ex class name ].
        ^ { r1. r3 }'
		iters: 20
		to: cases.
	self
		addCaseId: 't71_item4_young_old_wb_and_fused_ord_cmp'
		category: 'item4'
		body: '
        | oldArr youngArr out xs |
        oldArr := Array new: 6.
        Smalltalk garbageCollect.
        youngArr := { Object new. ''fresh''. #(1 2 3) }.
        1 to: 3 do: [ :i | oldArr at: i put: (youngArr at: i) ].
        4 to: 6 do: [ :i | oldArr at: i put: i ].
        Smalltalk garbageCollect.
        out := OrderedCollection new.
        out add: (oldArr at: 2); add: (oldArr at: 3); add: (oldArr at: 5).
        xs := { -2. 0. 5. -1.5. 0.0. 2.5. Float nan }.
        xs do: [ :a |
            xs do: [ :b |
                | m |
                m := 0.
                a < b ifTrue: [ m := m + 1 ].
                a > b ifTrue: [ m := m + 2 ].
                a <= b ifTrue: [ m := m + 4 ].
                a >= b ifTrue: [ m := m + 8 ].
                out add: m ] ].
        ^ out asArray'
		iters: 10
		to: cases
]

{ #category : 'cases - categories' }
LLVMDiffFuzzTargetedCorpus >> addMilestone1CasesTo: cases [

	self
		addCaseId: 't61_m1_newspace_aot_method_mutate_and_scavenge'
		category: 'milestone1'
		body: '
        | orig copy res1 res2 garbage m1 v1 v2 v3 litIdx cls sel |
        orig := Integer >> #gcd:.
        copy := orig copy.
        res1 := copy valueWithReceiver: 48 arguments: #(18).
        "Force a scavenge while NewSpace copy is live, then re-execute"
        garbage := OrderedCollection new.
        1 to: 500 do: [ :i | garbage add: (ByteArray new: 128) ].
        Smalltalk garbageCollectMost.
        res2 := copy valueWithReceiver: 84 arguments: #(30).
        "Install a fresh NewSpace method under a selector, warm it in methodCache/JIT/PIC,
         mutate a literal, scavenge, and verify the updated result via normal sends."
        cls := Object newAnonymousSubclass.
        sel := #m1TmpMutateCheck.
        m1 := cls compiler source: ''m1TmpMutateCheck ^ 111 + 222''; compile.
        [
            | inst |
            cls addSelectorSilently: sel withMethod: m1.
            inst := cls new.
            v1 := 0.
            25 timesRepeat: [ v1 := inst perform: sel ].
            litIdx := (1 to: m1 numLiterals) detect: [ :i | (m1 literalAt: i) = 111 ] ifNone: [ 0 ].
            litIdx > 0 ifTrue: [ m1 literalAt: litIdx put: 333 ].
            Smalltalk garbageCollectMost.
            v2 := 0.
            25 timesRepeat: [ v2 := inst perform: sel ].
            v3 := m1 valueWithReceiver: inst arguments: #().
        ] ensure: [
            cls removeSelectorSilently: sel.
        ].
        ^ { res1. res2. v1. v2. v3 }'
		iters: 10
		stackOracleOnly: true
		to: cases.
	self
		addCaseId: 't62_m1_mixed_arith_eq_and_non_numeric_edges'
		category: 'milestone1'
		body: '
        | out p53 p53f e1 e2 |
        out := OrderedCollection new.
        out add: ($a = $a); add: ($a = $b); add: ($a = 97); add: (97 = $a).
        out add: ($a ~= $a); add: ($a ~= $b); add: ($a ~= 97); add: (97 ~= $a).
        out add: (1 = nil); add: (nil = 1); add: (1 = #a); add: (#a = 1).
        out add: (1 ~= nil); add: (nil ~= 1); add: (1 ~= #a); add: (#a ~= 1).
        out add: (1.0 = nil); add: (1.0 = #a); add: (1.0 = $a); add: (1.0 ~= nil).
        p53 := 1 bitShift: 53.
        p53f := p53 asFloat.
        out add: (p53 = p53f); add: (p53f = p53).
        out add: ((p53 + 1) = p53f); add: (p53f = (p53 + 1)).
        out add: ((p53 - 1) = p53f); add: (p53f = (p53 - 1)).
        out add: ((p53 + 1) > p53f); add: (p53f < (p53 + 1)).
        out add: ((p53 + 1) >= p53f); add: ((p53 + 1) <= p53f).
        e1 := [ $a < 3 ] on: Error do: [ :ex | ex class name ].
        e2 := [ $a + 1 ] on: Error do: [ :ex | ex class name ].
        out add: e1; add: e2.
        ^ out asArray'
		iters: 20
		stackOracleOnly: true
		to: cases.
	self
		addCaseId: 't63_m1_primitive_size_edge_formats'
		category: 'milestone1'
		body: '
        | out ctx wa cm |
        out := OrderedCollection new.
        ctx := thisContext.
        wa := WeakArray new: 5.
        cm := Object >> #yourself.
        out add: (ctx size >= 0).
        out add: (wa size); add: (wa basicSize).
        out add: (cm size); add: (cm basicSize).
        out add: ((Array new: 0) size); add: ((Array new: 7) size).
        out add: ((ByteString new: 0) size); add: ((ByteString new: 11) size).
        out add: ((ByteArray new: 13) size); add: ((WordArray new: 4) size).
        out add: ((ByteSymbol intern: ''helloWorld'') size).
        out add: ((WideString new: 3) size).
        ^ out asArray'
		iters: 20
		to: cases.
	self
		addCaseId: 't64_m1_smallint_zero_arg_as_character'
		category: 'milestone1'
		body: '
        | out sum e1 e2 |
        out := OrderedCollection new.
        out add: (0 asCharacter) asciiValue.
        out add: (65 asCharacter) asciiValue.
        out add: (16r1F600 asCharacter) codePoint.
        out add: ((Character value: 90) asciiValue).
        sum := 0.
        0 to: 127 do: [ :i | sum := sum + i asCharacter asciiValue ].
        out add: sum.
        e1 := [ -1 asCharacter ] on: Error do: [ :ex | ex class name ].
        e2 := [ 16r40000000 asCharacter ] on: Error do: [ :ex | ex class name ].
        out add: e1; add: e2.
        ^ out asArray'
		iters: 20
		to: cases.
	self
		addCaseId: 't65_m1_fullgc_clean_closure_redefine_invalidate'
		category: 'milestone1'
		body: '
        | cls owner orig repl blk before after restored |
        cls := Smalltalk at: #CleanBlockClosure ifAbsent: [ FullBlockClosure ].
        blk := [ 42 ].
        before := 0.
        25 timesRepeat: [ before := blk value ].
        "FullGC wipes g_jit_seen_bloom; then replace #value directly in methodDict and flush old method.
         Do NOT evaluate any other block (e.g. ensure:) while #value is replaced."
        Smalltalk garbageCollect.
        orig := cls lookupSelector: #value.
        orig == nil ifTrue: [ ^ { before. before. before } ].
        owner := orig methodClass.
        repl := owner compiler source: ''value ^ 9999''; compile.
        owner methodDict at: #value put: repl.
        orig flushCache.
        after := blk value.
        owner methodDict at: #value put: orig.
        repl flushCache.
        orig flushCache.
        restored := blk value.
        ^ { before. after. restored }'
		iters: 4
		to: cases
]

{ #category : 'cases - categories' }
LLVMDiffFuzzTargetedCorpus >> addMutationGcCasesTo: cases [

	self
		addCaseId: 't09_gc_inside_aot_loops'
		category: 'mutation_gc'
		body: '
        | s1 arr col inj d s2 |
        s1 := 0.
        1 to: 20 do: [ :i |
            i = 10 ifTrue: [ Smalltalk garbageCollectMost ].
            s1 := s1 + i ].
        arr := (1 to: 15) asArray.
        col := arr collect: [ :x |
            x = 7 ifTrue: [ Smalltalk garbageCollectMost ].
            x * 3 ].
        inj := arr inject: 0 into: [ :acc :x |
            x = 12 ifTrue: [ Smalltalk garbageCollectMost ].
            acc + x ].
        d := Dictionary new.
        1 to: 10 do: [ :i | d at: i put: i * 10 ].
        s2 := 0.
        d keysAndValuesDo: [ :k :v |
            k = 5 ifTrue: [ Smalltalk garbageCollectMost ].
            s2 := s2 + v ].
        ^ { s1. col. inj. s2 }'
		iters: 25
		to: cases.
	self
		addCaseId: 't10_dict_grow_during_iteration'
		category: 'mutation_gc'
		body: '
        | d seen |
        d := Dictionary new: 4.
        1 to: 4 do: [ :i | d at: i put: i ].
        seen := 0.
        d keysAndValuesDo: [ :k :v |
            seen := seen + 1.
            k = 2 ifTrue: [
                100 to: 120 do: [ :j | d at: j put: j ] ] ].
        ^ { d size. seen >= 4. (d at: 115) }'
		to: cases.
	self
		addCaseId: 't11_become_forward_objects_and_elements'
		category: 'mutation_gc'
		body: '
        | a b arr sum |
        a := Array with: 1 with: 2.
        b := Array with: 100 with: 200 with: 300.
        arr := Array with: a with: (Array with: 5).
        sum := 0.
        arr do: [ :el |
            sum := sum + el size.
            el == a ifTrue: [ a becomeForward: b ] ].
        ^ { sum. (arr at: 1) size. (arr at: 1) at: 3 }'
		to: cases
]

{ #category : 'cases - categories' }
LLVMDiffFuzzTargetedCorpus >> addPolySendsCasesTo: cases [

	self
		addCaseId: 't29_pic_to_megamorphic_and_become'
		category: 'poly_sends'
		body: '
        | objs out x y |
        x := DiffFuzzCase new.
        y := DiffFuzzSub new.
        objs := { 1. 2.5. ''ab''. #(1 2 3). #[4 5]. (1@2). true. nil. (Dictionary with: #a -> 1). x }.
        out := OrderedCollection new.
        1 to: 3 do: [ :round |
            round = 2 ifTrue: [ x becomeForward: y ].
            round = 3 ifTrue: [ DiffFuzzCase adoptInstance: x ].
            objs do: [ :o | out add: o printString size ].
            out add: x polyVal ].
        ^ out asArray'
		to: cases.
	self
		addCaseId: 't30_dnu_and_perform_all_arities'
		category: 'poly_sends'
		body: '
        | p r0 r1 r2 r3 r4 |
        p := DiffFuzzDNU new.
        r0 := p perform: #fooBarBaz.
        r1 := p perform: #foo: with: 10.
        r2 := p perform: #foo:bar: with: 10 with: 20.
        r3 := p perform: #foo:bar:baz: withArguments: #(1 2 3).
        r4 := self helperSendDyn: 1 a2: 2 a3: 3 a4: 4 a5: 5 a6: 6.
        ^ { r0. r1. r2. r3. r4 }'
		to: cases.
	self
		addCaseId: 't31_super_send_chain'
		category: 'poly_sends'
		body: '
        | sub |
        sub := DiffFuzzSub new.
        ^ { sub polyVal. sub superVal }'
		to: cases.
	self
		addCaseId: 't72_sends_with_7_to_15_arguments'
		category: 'poly_sends'
		body: (self bodyForManyArgumentSendsAfter: '')
		to: cases.
	self
		addCaseId: 't73_sends_with_7_to_15_arguments_literal_index_above_31'
		category: 'poly_sends'
		body: (self bodyForManyArgumentSendsAfter: (String streamContents: [ :s |
					  1 to: 40 do: [ :i |
						  s nextPutAll: 'out add: ''literal' , i printString , '''. ' ] ]))
		to: cases
]

{ #category : 'cases - categories' }
LLVMDiffFuzzTargetedCorpus >> addQuickPrimsCasesTo: cases [

	self
		addCaseId: 't39_quick_ivars_and_markers'
		category: 'quick_prims_interrupts'
		body: '
        | o |
        o := DiffFuzzCase new.
        o setIvs: 11 b: 22 c: 33.
        ^ { o getIv1. o getIv2. o getIv3. o retSelf == o. o retTrue. o retFalse. o retNil }'
		to: cases.
	self
		addCaseId: 't40_fork_yield_semaphore_in_loop'
		category: 'quick_prims_interrupts'
		body: '
        | sem log p |
        sem := Semaphore new.
        log := OrderedCollection new.
        p := [
            1 to: 5 do: [ :i |
                log add: (#bg -> i).
                Processor yield ].
            sem signal
        ] forkAt: Processor activePriority.
        1 to: 5 do: [ :i |
            log add: (#fg -> i).
            Processor yield ].
        sem wait.
        ^ { log size. (log count: [ :a | a key = #bg ]). (log count: [ :a | a key = #fg ]) }'
		iters: 10
		to: cases
]

{ #category : 'cases - categories' }
LLVMDiffFuzzTargetedCorpus >> addReadonlyFastpathCasesTo: cases [

	self
		addCaseId: 't01_immutable_literal_array'
		category: 'readonly_fastpath'
		body: '
        | arr res |
        arr := #(1 2 3).
        res := [ arr at: 1 put: 5 ] on: Error do: [ :e | e class name ].
        ^ { res. arr copy }'
		to: cases.
	self
		addCaseId: 't02_immutable_string_symbol'
		category: 'readonly_fastpath'
		body: '
        | r1 r2 r3 |
        r1 := [ ''abc'' at: 1 put: $z ] on: Error do: [ :e | e class name ].
        r2 := [ #hello at: 1 put: $z ] on: Error do: [ :e | e class name ].
        r3 := [ #[1 2 3] at: 1 put: 9 ] on: Error do: [ :e | e class name ].
        ^ { r1. r2. r3 }'
		to: cases.
	self
		addCaseId: 't03_bytearray_bounds_and_vals'
		category: 'readonly_fastpath'
		body: '
        | ba r1 r2 r3 r4 r5 |
        ba := ByteArray new: 4.
        ba at: 1 put: 0; at: 2 put: 255.
        r1 := [ ba at: 3 put: 256 ] on: Error do: [ :e | e class name ].
        r2 := [ ba at: 3 put: -1 ] on: Error do: [ :e | e class name ].
        r3 := [ ba at: 0 ] on: Error do: [ :e | e class name ].
        r4 := [ ba at: 5 ] on: Error do: [ :e | e class name ].
        r5 := [ ba at: 1.5 ] on: Error do: [ :e | e class name ].
        ^ { ba. r1. r2. r3. r4. r5 }'
		to: cases.
	self
		addCaseId: 't04_bytestring_wide_upgrade_become'
		category: 'readonly_fastpath'
		body: '
        | s r1 r2 |
        s := ''abcd'' copy.
        s at: 2 put: (Character codePoint: 16r1F600).
        r1 := s class name.
        r2 := (s at: 2) codePoint.
        ^ { r1. r2. s size. (s at: 1) codePoint. (s at: 4) codePoint }'
		to: cases.
	self
		addCaseId: 't05_at_atput_oob_and_types'
		category: 'readonly_fastpath'
		body: '
        | arr r1 r2 r3 r4 s |
        arr := Array with: 10 with: 20 with: 30.
        r1 := [ arr at: 0 ] on: Error do: [ :e | e class name ].
        r2 := [ arr at: 4 ] on: Error do: [ :e | e class name ].
        r3 := [ arr at: 1.5 put: 99 ] on: Error do: [ :e | e class name ].
        s := ''xyz'' copy.
        r4 := [ s at: 2 put: 42 ] on: Error do: [ :e | e class name ].
        ^ { r1. r2. r3. r4. arr. s }'
		to: cases
]

{ #category : 'cases - categories' }
LLVMDiffFuzzTargetedCorpus >> addSmallIntBoundsCasesTo: cases [

	self
		addCaseId: 't12_smallint_max_min_arith'
		category: 'smallint_bounds'
		body: '
        | mx mn r |
        mx := SmallInteger maxVal.
        mn := SmallInteger minVal.
        r := OrderedCollection new.
        r add: (mx + 0); add: (mx + 1); add: (mx + 2); add: (mx - 1).
        r add: (mn - 0); add: (mn - 1); add: (mn - 2); add: (mn + 1).
        r add: mx negated; add: mn negated.
        r add: (mx * 2); add: (mn * 2); add: (mn * -1); add: (mx * -1).
        r add: (mx + mn); add: (mn - mx); add: (mx - mn).
        r add: (mn // -1); add: (mn quo: -1); add: (mn \\ -1); add: (mn rem: -1).
        r add: (mx // 2); add: (mn // 2); add: (mx \\ 7); add: (mn \\ 7).
        ^ r asArray'
		to: cases.
	self
		addCaseId: 't13_smallint_bitshift_boundaries'
		category: 'smallint_bounds'
		body: '
        | r |
        r := OrderedCollection new.
        #(0 1 59 60 61 62 63 64 -1 -59 -60 -61 -64) do: [ :sh |
            r add: (1 bitShift: sh).
            r add: (-1 bitShift: sh).
            r add: (SmallInteger maxVal bitShift: sh).
            r add: (SmallInteger minVal bitShift: sh) ].
        ^ r asArray'
		to: cases.
	self
		addCaseId: 't14_fused_inc_dec_at_smallint_boundary'
		category: 'smallint_bounds'
		body: '
        | x y z |
        x := SmallInteger maxVal - 2.
        y := SmallInteger minVal + 2.
        z := OrderedCollection new.
        5 timesRepeat: [
            x := x + 1.
            y := y - 1.
            z add: x; add: y ].
        ^ z asArray'
		to: cases.
	self
		addCaseId: 't15_todo_loop_smallint_overflow'
		category: 'smallint_bounds'
		body: '
        | s |
        s := OrderedCollection new.
        (SmallInteger maxVal - 2) to: (SmallInteger maxVal + 2) do: [ :i | s add: i ].
        ^ s asArray'
		to: cases.
	self
		addCaseId: 't16_fused_add_temp_overflow'
		category: 'smallint_bounds'
		body: '
        | a b res |
        a := SmallInteger maxVal - 5.
        b := 3.
        res := OrderedCollection new.
        4 timesRepeat: [
            a := a + b.
            res add: a ].
        ^ res asArray'
		to: cases
]

{ #category : 'cases - categories' }
LLVMDiffFuzzTargetedCorpus >> addStage2CasesTo: cases [

	self
		addCaseId: 't48_stage2_inject_into_all_ops_and_edge_cases'
		category: 'stage2_aot'
		body: '
        | big arr s1 s2 s3 s4 s5 ov1 ov2 ov3 mix sh1 sh2 sh3 |
        big := (1 to: 70000) asArray.
        s1 := big inject: 0 into: [ :s :x | s + x ].
        arr := #(3 5 7 11 13).
        s2 := arr inject: 10 into: [ :s :x | x + s ].
        s3 := arr inject: 100 into: [ :s :x | s - x ].
        s4 := arr inject: 2 into: [ :s :x | s * x ].
        s5 := arr inject: 2 into: [ :s :x | x * s ].
        ov1 := { 1. 2. 3 } inject: (SmallInteger maxVal - 2) into: [ :s :x | s + x ].
        ov2 := { 1. 2. 3 } inject: (SmallInteger minVal + 2) into: [ :s :x | s - x ].
        ov3 := { 2. 2. 2 } inject: (SmallInteger maxVal // 3) into: [ :s :x | s * x ].
        mix := { 1. 2. 3.5. 4 } inject: 0 into: [ :s :x | s + x ].
        sh1 := arr inject: 99 into: [ :s :x | 0 ].
        sh2 := arr inject: 99 into: [ :s :x | s ].
        sh3 := arr inject: 99 into: [ :s :x | x ].
        ^ { s1. s2. s3. s4. s5. ov1. ov2. ov3. mix. sh1. sh2. sh3 }'
		iters: 20
		to: cases.
	self
		addCaseId: 't49_stage2_point_add_sub_fastpath'
		category: 'stage2_aot'
		body: '
        | p1 p2 p3 p4 p5 p6 p7 p8 p9 |
        p1 := (10 @ 20) + (3 @ -7).
        p2 := (10 @ 20) - (3 @ -7).
        p3 := (SmallInteger maxVal @ 1) + (5 @ 2).
        p4 := (1 @ SmallInteger minVal) - (2 @ 5).
        p5 := (1.5 @ 2) + (3 @ 4.25).
        p6 := (5.5 @ 2.0) - (1.5 @ 3).
        p7 := (10 @ 20) + 5.
        p8 := (10 @ 20) - 5.
        p9 := (10 @ 20) + 1.5.
        ^ { p1. p2. p3. p4. p5. p6. p7. p8. p9 }'
		to: cases.
	self
		addCaseId: 't50_stage2_clean_block_closures'
		category: 'stage2_clean_blocks'
		body: '
        | b0 b1 b2 e1 e2 e3 col inj |
        b0 := [ 42 ].
        b1 := [ :x | x * 3 + 1 ].
        b2 := [ :a :b | a * 10 + b ].
        e1 := [ b1 value ] on: Error do: [ :e | e class name ].
        e2 := [ b0 value: 1 ] on: Error do: [ :e | e class name ].
        e3 := [ b1 value: 1 value: 2 ] on: Error do: [ :e | e class name ].
        col := #(1 2 3 4 5) collect: [ :x | x + 10 ].
        inj := #(1 2 3 4 5) inject: 0 into: [ :s :x | s + x ].
        ^ { b0 value. (b1 value: 7). (b2 value: 3 value: 4). e1. e2. e3. col. inj }'
		to: cases.
	self
		addCaseId: 't51_stage2_fused_is_nil_and_dup_is_nil'
		category: 'stage2_superinsns'
		body: '
        | vals out fwd r1 r2 x |
        vals := { nil. 0. false. true. #sym. Object new }.
        out := OrderedCollection new.
        vals do: [ :v |
            nil.
            out add: (v ifNil: [ 1 ] ifNotNil: [ :u | u class name ]).
            out add: (v ifNotNil: [ 2 ] ifNil: [ 3 ]).
            out add: (v == nil ifTrue: [ 4 ] ifFalse: [ 5 ]).
            out add: (v == nil ifFalse: [ 6 ] ifTrue: [ 7 ]) ].
        fwd := Array with: 1.
        fwd becomeForward: nil.
        r1 := fwd ifNil: [ #fwdNil ] ifNotNil: [ #fwdNotNil ].
        r2 := fwd ifNotNil: [ :u | u ] ifNil: [ #dupFwdNil ].
        x := SmallInteger minVal.
        ^ { out asArray. r1. r2. (x - 1). (10 - 1) }'
		to: cases.
	self
		addCaseId: 't52_stage2_fused_ivar_temp_ret_and_send0'
		category: 'stage2_superinsns'
		body: '
        | o ctx t1 r1 r2 r3 |
        o := DiffFuzzCase new.
        o setIvs: 101 b: 202 c: 303.
        t1 := o.
        ctx := thisContext.
        r1 := { o getIv1. t1 getIv2. self retSelf == self. self retTrue. self retFalse. self retNil }.
        r2 := [ nil ] value.
        r3 := { ctx receiver == self. ctx method selector }.
        ^ { r1. r2. r3 }'
		to: cases.
	self
		addCaseId: 't53_stage2_opal_compile_roundtrip'
		category: 'stage2_superinsns'
		body: '
        | cm1 cm2 |
        cm1 := OpalCompiler new source: ''m1: x | t | t := x ifNil: [ 0 ] ifNotNil: [ :v | v + 1 ]. ^ t''; compile.
        cm2 := OpalCompiler new source: ''m2: a | s | s := 0. 1 to: a size do: [ :i | s := s + (a at: i) ]. ^ s''; compile.
        ^ { cm1 numArgs. cm1 numTemps. cm2 numArgs. cm2 numTemps }'
		iters: 10
		to: cases
]

{ #category : 'cases - categories' }
LLVMDiffFuzzTargetedCorpus >> addStage3SimdCasesATo: cases [

	self
		addCaseId: 't54_stage3_simd_string_compare_and_collation'
		category: 'stage3_simd'
		body: '
        | ciOrder revOrder out s1 s2 sA sa w1 |
        ciOrder := String newCaseInsensitiveOrder.
        revOrder := ByteArray new: 256.
        1 to: 256 do: [ :i | revOrder at: i put: 256 - i ].
        out := OrderedCollection new.
        #(0 1 7 15 16 17 31 32 33 63 64 65 2050 4096) do: [ :len |
            s1 := String new: len withAll: $m.
            s2 := s1 copy.
            out add: (s1 = s2).
            out add: (s1 compareWith: s2 collated: ciOrder).
            out add: (s1 compareWith: s2 collated: revOrder).
            len > 0 ifTrue: [
                s2 at: len put: $n.
                out add: (s1 compareWith: s2 collated: ciOrder).
                out add: (s1 compareWith: s2 collated: revOrder).
                out add: (s1 < s2).
                s2 at: 1 put: (Character value: 0).
                out add: (s1 compareWith: s2 collated: ciOrder).
                s2 at: 1 put: (Character value: 255).
                out add: (s1 compareWith: s2 collated: revOrder) ] ].
        "Degenerate case-only diffs (> 4 false diffs) exercising scalar switch"
        sA := String new: 100 withAll: $A.
        sa := String new: 100 withAll: $a.
        out add: (sA compareWith: sa collated: ciOrder).
        sa at: 97 put: $b.
        out add: (sA compareWith: sa collated: ciOrder).
        "ByteString vs WideString fallback & ByteString class>>compare:with:collated:"
        w1 := ''hello'' asWideString.
        out add: (''hello'' = w1).
        out add: (w1 = ''hello'').
        out add: (ByteString compare: ''abc'' with: ''abd'' collated: revOrder).
        out add: (ByteString compare: ''abc'' with: ''abc'' collated: ciOrder).
        ^ out asArray'
		iters: 12
		to: cases.
	self
		addCaseId: 't55_stage3_simd_index_of_and_find_first'
		category: 'stage3_simd'
		body: '
        | out s ba set0 set1 set4 set8 set9 set255 set257 e1 e2 |
        out := OrderedCollection new.
        #(0 1 15 16 17 31 32 33 63 64 65 4096) do: [ :len |
            s := String new: len withAll: $a.
            len > 0 ifTrue: [ s at: len put: $Z ].
            out add: (s indexOf: $Z startingAt: 1).
            out add: (s indexOf: $Z startingAt: (len max: 1)).
            out add: (s indexOf: $Z startingAt: len + 1).
            out add: (s indexOf: $q startingAt: 1).
            out add: (ByteString indexOfAscii: -1 inString: s startingAt: 1).
            out add: (ByteString indexOfAscii: 256 inString: s startingAt: 1).
            ba := ByteArray new: len withAll: 11.
            len > 0 ifTrue: [ ba at: len put: 250 ].
            out add: (ba indexOf: 250 startingAt: 1) ].
        s := (String new: 120 withAll: $a) , ''XYZ'' , (String new: 50 withAll: $a).
        set0 := ByteArray new: 256 withAll: 0.
        set1 := set0 copy. set1 at: $Z asciiValue + 1 put: 1.
        set4 := set1 copy.
        #($W $X $Y) do: [ :c | set4 at: c asciiValue + 1 put: 1 ].
        set8 := set4 copy.
        #($P $Q $R $S) do: [ :c | set8 at: c asciiValue + 1 put: 1 ].
        set9 := set8 copy. set9 at: $T asciiValue + 1 put: 1.
        set255 := ByteArray new: 255 withAll: 1.
        set257 := ByteArray new: 257 withAll: 1.
        out add: (ByteString findFirstInString: s inSet: set0 startingAt: 1).
        out add: (ByteString findFirstInString: s inSet: set1 startingAt: 1).
        out add: (ByteString findFirstInString: s inSet: set4 startingAt: 1).
        out add: (ByteString findFirstInString: s inSet: set8 startingAt: 1).
        out add: (ByteString findFirstInString: s inSet: set9 startingAt: 1).
        out add: (ByteString findFirstInString: s inSet: set255 startingAt: 1).
        out add: (ByteString findFirstInString: s inSet: set257 startingAt: 1).
        e1 := [ ByteString indexOfAscii: 65 inString: ''abc'' startingAt: 0 ] on: Error do: [ :e | e class name ].
        e2 := [ ByteString findFirstInString: ''abc'' inSet: set1 startingAt: 0 ] on: Error do: [ :e | e class name ].
        out add: e1; add: e2.
        ^ out asArray'
		iters: 12
		to: cases.
	self
		addCaseId: 't56_stage3_simd_find_substring'
		category: 'stage3_simd'
		body: '
        | out body manyTbl |
        out := OrderedCollection new.
        #(0 1 15 16 17 31 32 33 64 200) do: [ :pad |
            body := (String new: pad withAll: $a) , ''NeedleHere'' , (String new: 20 withAll: $b).
            out add: (body findString: ''Needle'' startingAt: 1 caseSensitive: true).
            out add: (body findString: ''needle'' startingAt: 1 caseSensitive: false).
            out add: (body findString: ''needle'' startingAt: 1 caseSensitive: true).
            out add: (body findString: ''H'' startingAt: 1 caseSensitive: true).
            out add: (body findString: '''' startingAt: 1 caseSensitive: true).
            out add: (body findString: ''Needle'' startingAt: -5 caseSensitive: true).
            out add: (body findString: ''Missing'' startingAt: 1 caseSensitive: false) ].
        "Custom matchTable mapping >4 chars to same value (exercises scalar fallback)"
        manyTbl := ByteArray new: 256.
        1 to: 256 do: [ :i | manyTbl at: i put: (i - 1) \\ 16 ].
        body := (String new: 80 withAll: $a) , ''xyz''.
        out add: (body findSubstring: ''xyz'' in: body startingAt: 1 matchTable: manyTbl).
        out add: ((''abc'' , (Character codePoint: 16r1F600) asString , ''def'') findString: ''def'' startingAt: 1 caseSensitive: true).
        ^ out asArray'
		iters: 12
		to: cases.
	self
		addCaseId: 't57_stage3_simd_replace_overlap_immut_formats'
		category: 'stage3_simd'
		body: '
        | out s dst src ba wa fa imm e1 e2 e3 |
        out := OrderedCollection new.
        "Disjoint byte/word/float32 copies across small, unaligned, and large (>2040B overflow) lengths"
        #(0 1 7 15 16 17 31 32 33 63 64 65 2060) do: [ :len |
            src := ByteArray new: len.
            1 to: len do: [ :i | src at: i put: (i * 7) \\ 256 ].
            dst := ByteArray new: len withAll: 0.
            dst replaceFrom: 1 to: len with: src startingAt: 1.
            out add: (dst = src) ].
        "Overlapping self-copy: forward-safe (repStart > start) across deltas 1,3,15,16,17,32"
        #(1 3 15 16 17 32) do: [ :delta |
            ba := (1 to: 80) asByteArray.
            ba replaceFrom: 1 to: 80 - delta with: ba startingAt: 1 + delta.
            out add: (ba copyFrom: 1 to: 20); add: (ba copyFrom: 61 to: 80) ].
        "Overlapping self-copy: backward shift (repStart < start) MUST match periodic forward loop"
        #(1 2 7 15 16 17) do: [ :delta |
            s := (String withAll: ((1 to: 64) collect: [ :i | Character value: 65 + ((i - 1) \\ 26) ])).
            s replaceFrom: 1 + delta to: 64 with: s startingAt: 1.
            out add: s ].
        "Self-copy with repStart == start (no-op)"
        s := ''abcdefghijklmnopqrstuvwxyz0123456789'' copy.
        s replaceFrom: 5 to: 30 with: s startingAt: 5.
        out add: s.
        "WordArray / Float32Array / DoubleByteArray / cross-format ByteString<-ByteArray"
        wa := WordArray withAll: (1 to: 40).
        fa := Float32Array new: 40.
        fa replaceFrom: 1 to: 40 with: wa startingAt: 1.
        out add: (fa at: 1) isFinite; add: (fa hash).
        s := String new: 20 withAll: $x.
        s replaceFrom: 3 to: 18 with: ((65 to: 80) asByteArray) startingAt: 1.
        out add: s.
        "Immutability: empty range succeeds, non-empty raises ModificationForbidden, stop < start-1 raises SubscriptOutOfBounds"
        imm := ''immutable-string-payload'' copy.
        imm beReadOnlyObject.
        imm replaceFrom: 5 to: 4 with: ''zzzz'' startingAt: 1.
        e1 := [ imm replaceFrom: 1 to: 4 with: ''zzzz'' startingAt: 1 ] on: Error do: [ :e | e class name ].
        e2 := [ imm replaceFrom: 5 to: 3 with: ''zzzz'' startingAt: 1 ] on: Error do: [ :e | e class name ].
        "ByteString<-WideString becomeForward fallback"
        s := ''hello world'' copy.
        s replaceFrom: 2 to: 4 with: (''ABC'' asWideString) startingAt: 1.
        e3 := s class name.
        out add: e1; add: e2; add: e3; add: s.
        ^ out asArray'
		iters: 12
		to: cases
]

{ #category : 'cases - categories' }
LLVMDiffFuzzTargetedCorpus >> addStage3SimdCasesBTo: cases [

	self
		addCaseId: 't58_stage3_simd_bytearray_equal'
		category: 'stage3_simd'
		body: '
        | out a b |
        out := OrderedCollection new.
        #(0 1 7 15 16 17 31 32 33 63 64 65 2060) do: [ :len |
            a := ByteArray new: len.
            1 to: len do: [ :i | a at: i put: (i * 13) \\ 256 ].
            b := a copy.
            out add: (a = a); add: (a = b).
            len > 0 ifTrue: [
                b at: len put: ((b at: len) bitXor: 1).
                out add: (a = b).
                b at: len put: (a at: len).
                b at: 1 put: ((b at: 1) bitXor: 1).
                out add: (a = b) ] ].
        out add: (#[1 2 3] = #[1 2]).
        out add: (#[65 66] = ''AB'').
        out add: (#[1 2] = 42).
        ^ out asArray'
		iters: 12
		to: cases.
	self
		addCaseId: 't59_stage3_simd_f32_array_ops_and_edge_cases'
		category: 'stage3_simd'
		body: '
        | out norm a b c e1 e2 e3 |
        norm := [ :fa |
            (1 to: fa size) collect: [ :i |
                | v |
                v := fa at: i.
                v isNaN ifTrue: [ #NaN ] ifFalse: [
                    v = 0.0 ifTrue: [ ((1.0 / v) < 0.0) ifTrue: [ #negZero ] ifFalse: [ #posZero ] ] ifFalse: [ v ] ] ] ].
        out := OrderedCollection new.
        #(0 1 2 3 4 7 8 9 15 16 17 33 513) do: [ :len |
            a := Float32Array new: len.
            b := Float32Array new: len.
            1 to: len do: [ :i |
                a at: i put: (i asFloat * 0.25 - 5.0).
                b at: i put: ((i \\ 7) asFloat + 1.5) ].
            c := a copy. c primAddArray: b. out add: c hash.
            c := a copy. c primSubArray: b. out add: c hash.
            c := a copy. c primMulArray: b. out add: c hash.
            c := a copy. c primDivArray: b. out add: c hash.
            "Self-aliasing"
            c := b copy. c primAddArray: c. out add: c hash.
            c := b copy. c primSubArray: c. out add: c hash.
            c := b copy. c primMulArray: c. out add: c hash.
            c := b copy. c primDivArray: c. out add: c hash ].
        "Special IEEE-754 values: -0.0, +0.0, Inf, -Inf, NaN, subnormal, rounding tie"
        a := Float32Array withAll: { -0.0. 0.0. Float infinity. Float negativeInfinity. Float nan. 1.0e-40. 16777216.0. -1.5 }.
        b := Float32Array withAll: { -0.0. -0.0. 1.0. Float infinity. 2.0. 1.0e-40. 1.0. 2.0 }.
        c := a copy. c primAddArray: b. out add: (norm value: c).
        c := a copy. c primSubArray: b. out add: (norm value: c).
        c := a copy. c primMulArray: b. out add: (norm value: c).
        "Div with -0.0 in divisor MUST fail without mutating receiver"
        a := Float32Array withAll: { 10.0. 20.0. 30.0. 40.0. 50.0 }.
        b := Float32Array withAll: { 2.0. 2.0. 2.0. 2.0. -0.0 }.
        e1 := [ a primDivArray: b ] on: Error do: [ :e | e class name ].
        out add: e1; add: (norm value: a).
        "Self-alias div containing 0.0 MUST fail without mutating"
        e2 := [ b primDivArray: b ] on: Error do: [ :e | e class name ].
        out add: e2; add: (norm value: b).
        "Length mismatch"
        e3 := [ (Float32Array new: 4) primAddArray: (Float32Array new: 5) ] on: Error do: [ :e | e class name ].
        out add: e3.
        ^ out asArray'
		iters: 12
		to: cases.
	self
		addCaseId: 't60_stage3_simd_f32_scalar_eq_hash'
		category: 'stage3_simd'
		body: '
        | out norm a b c |
        norm := [ :fa |
            (1 to: fa size) collect: [ :i |
                | v |
                v := fa at: i.
                v isNaN ifTrue: [ #NaN ] ifFalse: [
                    v = 0.0 ifTrue: [ ((1.0 / v) < 0.0) ifTrue: [ #negZero ] ifFalse: [ #posZero ] ] ifFalse: [ v ] ] ] ].
        out := OrderedCollection new.
        #(0 1 2 3 4 7 8 9 15 16 17 33 513) do: [ :len |
            a := Float32Array new: len.
            1 to: len do: [ :i | a at: i put: (i asFloat * 0.5 - 3.25) ].
            b := a copy.
            out add: (a = b); add: (a hash).
            len > 0 ifTrue: [
                b at: len put: (b at: len) + 1.0.
                out add: (a = b) ].
            "Exact binary32 scalar & non-binary32 double scalar (0.1, 1/3)"
            c := a copy. c primAddScalar: 0.125. out add: c hash.
            c := a copy. c primAddScalar: 0.1. out add: c hash.
            c := a copy. c primSubScalar: (1.0 / 3.0). out add: c hash.
            c := a copy. c primMulScalar: Float pi. out add: c hash.
            c := a copy. c primDivScalar: 3.0. out add: c hash ].
        "Special scalars: -0.0, 0.0 (div by 0.0 -> Inf/NaN), Inf, NaN"
        a := Float32Array withAll: { -0.0. 0.0. 1.0. -2.0. Float infinity. 1.0e-40. 16777216.0. 3.5 }.
        c := a copy. c primAddScalar: -0.0. out add: (norm value: c).
        c := a copy. c primSubScalar: 0.0. out add: (norm value: c).
        c := a copy. c primMulScalar: -0.0. out add: (norm value: c).
        c := a copy. c primDivScalar: 0.0. out add: (norm value: c).
        c := a copy. c primAddScalar: Float nan. out add: (norm value: c).
        "IEEE-754 equality: -0.0 = +0.0 is TRUE; NaN = NaN is FALSE"
        a := Float32Array withAll: { -0.0. 1.0. 2.0. 3.0. 4.0. 5.0. 6.0. 7.0. -0.0 }.
        b := Float32Array withAll: {  0.0. 1.0. 2.0. 3.0. 4.0. 5.0. 6.0. 7.0.  0.0 }.
        out add: (a = b).
        a at: 5 put: Float nan.
        b at: 5 put: Float nan.
        out add: (a = b).
        a at: 5 put: 4.0. b at: 5 put: 4.0.
        a at: 9 put: Float nan. b at: 9 put: Float nan.
        out add: (a = b).
        ^ out asArray'
		iters: 12
		to: cases
]

{ #category : 'cases - categories' }
LLVMDiffFuzzTargetedCorpus >> addThisContextCasesTo: cases [

	self
		addCaseId: 't20_thiscontext_tempAt_put_hot'
		category: 'thiscontext'
		body: '
        | a b c blk |
        a := 10.
        b := 20.
        c := 0.
        blk := [ :delta |
            thisContext outerContext tempAt: 1 put: (a + delta).
            a ].
        1 to: 5 do: [ :i |
            blk value: i.
            c := c + a + b ].
        ^ { a. b. c }'
		to: cases.
	self
		addCaseId: 't21_thiscontext_self_temp_mutation'
		category: 'thiscontext'
		body: '
        | x y |
        x := 1.
        y := 2.
        thisContext tempAt: 1 put: 42.
        thisContext tempAt: 2 put: x + 100.
        ^ { x. y. (thisContext tempAt: 1). (thisContext tempAt: 2) }'
		to: cases.
	self
		addCaseId: 't22_thiscontext_quick_ivar_guard'
		category: 'thiscontext'
		body: '
        | ctx r1 r2 |
        ctx := thisContext.
        r1 := ctx sender class name.
        r2 := ctx pc isInteger.
        ^ { r1. r2. ctx method selector. ctx stackPtr >= 0. ctx receiver class name }'
		to: cases
]

{ #category : 'private' }
LLVMDiffFuzzTargetedCorpus >> bodyForManyArgumentSendsAfter: statementsSource [
	"One polymorphic site per arity: a plain method, an override that calls super, and
	 doesNotUnderstand:. statementsSource can use up low literal indices."

	^ String streamContents: [ :s |
		  s nextPutAll: '
        | out |
        out := OrderedCollection new.
        '.
		  s nextPutAll: statementsSource.
		  s nextPutAll: '
        1 to: 3 do: [ :k |
            | rcvr |
            rcvr := k = 1 ifTrue: [ DiffFuzzCase new ] ifFalse: [
                k = 2 ifTrue: [ DiffFuzzSub new ] ifFalse: [ DiffFuzzDNU new ] ].'.
		  #( 7 8 9 14 15 ) do: [ :n |
			  s nextPutAll: '
            out add: (rcvr'.
			  1 to: n do: [ :i |
				  s nextPutAll: ' m' , i printString , ': k + ' , (i * i) printString ].
			  s nextPutAll: ').' ].
		  s nextPutAll: ' ].
        ^ out asArray' ]
]

{ #category : 'private' }
LLVMDiffFuzzTargetedCorpus >> bodyForT34ExtAOver256Literals [

	^ String streamContents: [ :s |
		  s
			  nextPutAll: '| sum |';
			  lf;
			  nextPutAll: '        sum := 0.';
			  lf.
		  0 to: 269 do: [ :i |
			  s
				  nextPutAll: '        sum := sum + (''lit_';
				  nextPutAll: (self pad3Digits: i);
				  nextPutAll: ''' size).';
				  lf ].
		  s nextPutAll: '        ^ sum' ]
]

{ #category : 'private' }
LLVMDiffFuzzTargetedCorpus >> bodyForT34bExtAOver256LiteralsFullClosure [

	^ String streamContents: [ :s |
		  s
			  nextPutAll: '| sum copied remote blk hasExtAFcl m |';
			  lf;
			  nextPutAll: '        sum := 0.';
			  lf.
		  0 to: 269 do: [ :i |
			  s
				  nextPutAll: '        sum := sum + (''cl_lit_';
				  nextPutAll: (self pad3Digits: i);
				  nextPutAll: ''' size).';
				  lf ].
		  s nextPutAll: '        copied := 7.
        remote := 10.
        blk := [ :x |
            remote := remote + x.
            copied + remote + (thisContext sender tempAt: 1) ].
        1 to: 5 do: [ :i | sum := sum + (blk value: i) ].
        m := thisContext method.
        hasExtAFcl := (m initialPC to: m endPC - 2) anySatisfy: [ :pc |
            (m at: pc) = 224 and: [ (m at: pc + 2) = 249 ] ].
        hasExtAFcl ifFalse: [ self error: ''Expected extA+pushFullClosure opcode pair (224 + 249)'' ].
        ^ { sum. remote. hasExtAFcl }' ]
]

{ #category : 'private' }
LLVMDiffFuzzTargetedCorpus >> bodyForT35LongForwardBackwardJumps [

	^ String streamContents: [ :s |
		  s nextPutAll: '| x i |
        x := 0.
        i := 0.
        [ i < 4 ] whileTrue: [
            i := i + 1.
            (i bitAnd: 1) = 1 ifTrue: [
'.
		  0 to: 94 do: [ :i |
			  s
				  nextPutAll: '            x := x + ';
				  nextPutAll: (i \\ 7 + 1) printString;
				  nextPut: $.;
				  lf ].
		  s nextPutAll: '            ] ifFalse: [
                x := x - 1
            ] ].
        ^ x' ]
]

{ #category : 'building' }
LLVMDiffFuzzTargetedCorpus >> buildTargetedCases [

	| cases |
	cases := OrderedCollection new: 81.
	self
		addReadonlyFastpathCasesTo: cases;
		addAotSubclassCasesTo: cases;
		addMutationGcCasesTo: cases;
		addSmallIntBoundsCasesTo: cases;
		addFloatMixedCasesTo: cases;
		addThisContextCasesTo: cases;
		addExceptionsNlrCasesTo: cases;
		addPolySendsCasesTo: cases;
		addExtRemoteClosuresCasesTo: cases;
		addDynamicCodeCasesTo: cases;
		addQuickPrimsCasesTo: cases;
		addAotCoreAndMiscCasesTo: cases;
		addStage2CasesTo: cases;
		addStage3SimdCasesATo: cases;
		addStage3SimdCasesBTo: cases;
		addMilestone1CasesTo: cases;
		addItem4CasesTo: cases;
		addBitsFormatsCasesTo: cases.
	^ cases asArray
]

{ #category : 'private' }
LLVMDiffFuzzTargetedCorpus >> pad3Digits: anInteger [

	| s |
	s := anInteger printString.
	[ s size < 3 ] whileTrue: [ s := '0' , s ].
	^ s
]
