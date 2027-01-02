"
I am the comprehensive pure-Smalltalk offline Pass 3 AOT parity SUnit suite porting all edge cases from `test_m4_aot_spec.py`, `test_m5_aot_vectorize.py`, and `test_m7_known_sends.py`.

I verify:
- M4 profile JSON schema validation (`LLVMAOTMethodSpec`), 4-specialization capping, Unicode/type/hint rejection, duplicate ID rejection, multi-target IR lowering (`x86_64`, `aarch64`, `wasm64`), `--address32`, `--debug-info` DWARF metadata, canonical triple adoption, loop-latch `!llvm.loop` sharing, inner-only nested loop hints, post-safepoint & OSR alias/type re-checks, `op 231` `popIntoArray` stack depth, `op 234` `extSend` with `extA`/`extB` + Entry-0 `dpc = 0`, and `extA + op 249` `pushFullClosure` (> 256 literals) bailout IP;
- M5 numeric array schema types (`Float32Array`, `Float64Array`, `WordArray`, `ByteArray`), `<= 256` strip-mined vector loops, integer reductions, strict-float literal preheader guards, size-only array bounds elision, 2-array RAW swap load-before-store safety, negative scalar-exactness rejections, and M1 poll-resume guard chains across `x86_64`, `aarch64`, and `wasm64`;
- M7 all 11 Layer B known-selector templates (`0..10`), `known_send_literals` normalization and all-or-nothing malformed dropping (zero `@llvmir_aot_verify_ksel` on drop), backward-compatible profiles, Hilbert zero residual sends, P2 cost-aware pinning (`#auto`, `#m6`, `#none`, `wasm64` & native `no-jit` parity), 1024-byte cap (`513`, `514`, `1024` accepted; `1025` rejected), high-PC OSR (> 512B), and `runtime_bridge.inc` C enum / `at_cache` parity when `pharo-vm` sources are present.

I have zero `LLVMOrcPlugin`, FFI, or `OSSubprocess` dependencies and run cleanly on stock Pharo 12-15 VMs (including `-DBUILD_BUNDLE=OFF`).
"
Class {
	#name : 'LLVMAOTOfflineParityTest',
	#superclass : 'TestCase',
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'running' }
LLVMAOTOfflineParityTest >> defaultTimeLimit [

	^ 120 seconds
]

{ #category : 'fixtures - M4 bytecodes' }
LLVMAOTOfflineParityTest >> byteSumBc [
	"sum := 0. i := 1. [i <= bytes size] whileTrue: [sum := sum + (bytes at: i). i := i + 1]. ^ sum (args=1, temps=3)"

	^ #[ 80 210 81 209 65 64 114 100 239 14 66 64 65 112 96 210 65 81 96 209 225 255 237 236 66 92 ]
]

{ #category : 'fixtures - M4 bytecodes' }
LLVMAOTOfflineParityTest >> c1StackAliasBc [
	"^ bytes at: self idx (args=1: bytes(0); temps=1)"

	^ #[ 64 76 128 112 92 ]
]

{ #category : 'fixtures - M4 bytecodes' }
LLVMAOTOfflineParityTest >> c1TempAliasLoopBc [
	"copy := bytes. sum := 0. i := 1. [i <= copy size] whileTrue: [self tick. sum := sum + (copy at: i). i := i + 1]. ^ sum (args=1, temps=4)"

	^ #[ 64 209 80 211 81 210 66 65 114 100 239 17 76 128 216 67 65 66 112 96 211 66 81 96 210 225 255 237 233 67 92 ]
]

{ #category : 'fixtures - M4 bytecodes' }
LLVMAOTOfflineParityTest >> extAFullClosureAtPc2Bc [
	"pushTemp 0 (pc=0), dup (pc=1), extA=1 + pushFullClosure(lit=258, nc=2, ignoreCtx=0) (pc=2..6), send #value (pc=7), returnTop (pc=8)"

	^ #[ 64 83 224 1 249 2 2 121 92 ]
]

{ #category : 'fixtures - M4 bytecodes' }
LLVMAOTOfflineParityTest >> extAFullClosureBc [
	"pushTemp 0, extA=1 + pushFullClosure(lit=258, nc=1, ignoreCtx=0), send #value, returnTop"

	^ #[ 64 224 1 249 2 1 121 92 ]
]

{ #category : 'fixtures - M4 bytecodes' }
LLVMAOTOfflineParityTest >> extSend10Bc [

	^ #[ 76 64 65 66 67 68 69 70 71 72 73 225 1 234 10 92 ]
]

{ #category : 'fixtures - M4 bytecodes' }
LLVMAOTOfflineParityTest >> extSend10ExtABc [

	^ #[ 76 64 65 66 67 68 69 70 71 72 73 224 1 225 1 234 18 92 ]
]

{ #category : 'fixtures - M4 bytecodes' }
LLVMAOTOfflineParityTest >> extSend8Bc [

	^ #[ 76 64 65 66 67 68 69 70 71 225 1 234 0 92 ]
]

{ #category : 'fixtures - M4 bytecodes' }
LLVMAOTOfflineParityTest >> floatArithBc [
	"^ (a + b) * a (args=2, temps=2)"

	^ #[ 64 65 96 64 104 92 ]
]

{ #category : 'fixtures - M4 bytecodes' }
LLVMAOTOfflineParityTest >> loopWithSendBc [
	"sum := 0. i := 1. [i <= arr size] whileTrue: [cb value. sum := sum + (arr at: i). i := i + 1]. ^ sum (args=2, temps=4)"

	^ #[ 80 211 81 210 66 64 114 100 239 17 65 121 216 67 64 66 112 96 211 66 81 96 210 225 255 237 233 67 92 ]
]

{ #category : 'fixtures - M4 bytecodes' }
LLVMAOTOfflineParityTest >> nestedLoopBc [
	"Outer header=4, inner header=11 (args=1, temps=4)"

	^ #[ 80 211 81 209 65 64 100 239 27 81 210 66 64 100 239 12 67 81 96 211 66 81 96 210 225 255 237 239 65 81 96 209 225 255 237 224 67 92 ]
]

{ #category : 'fixtures - M4 bytecodes' }
LLVMAOTOfflineParityTest >> smiSumBc [
	"acc := 0. i := 1. [i <= n] whileTrue: [acc := acc + i. i := i + 1]. ^ acc (args=1, temps=3)"

	^ #[ 80 210 81 209 65 64 100 239 12 66 65 96 210 65 81 96 209 225 255 237 239 66 92 ]
]

{ #category : 'fixtures - M4 bytecodes' }
LLVMAOTOfflineParityTest >> smiSumConst64Bc [
	"acc := 0. i := 1. [i <= 64] whileTrue: [acc := acc + i. i := i + 1]. ^ acc (args=0, temps=2)"

	^ #[ 80 209 81 208 64 232 64 100 239 12 65 64 96 209 64 81 96 208 225 255 237 238 65 92 ]
]

{ #category : 'fixtures - M5 bytecodes' }
LLVMAOTOfflineParityTest >> m5ByteCountBc [

	^ #[ 80 210 64 114 211 81 245 4 68 67 100 239 22 64 68 112 65 102 197 66 81 96 245 2 176 79 216 68 81 96 212 225 255 237 229 216 66 92 ]
]

{ #category : 'fixtures - M5 bytecodes' }
LLVMAOTOfflineParityTest >> m5ByteDivCmpBc [

	^ #[ 80 209 64 114 210 81 245 3 67 66 100 239 24 64 67 112 32 105 33 102 197 65 81 96 245 1 176 79 216 67 81 96 211 225 255 237 227 216 65 92 ]
]

{ #category : 'fixtures - M5 bytecodes' }
LLVMAOTOfflineParityTest >> m5ByteDivCmpPushIntBc [

	^ #[ 80 209 64 114 210 81 245 3 67 66 100 239 25 64 67 112 232 10 105 33 102 197 65 81 96 245 1 176 79 216 67 81 96 211 225 255 237 226 216 65 92 ]
]

{ #category : 'fixtures - M5 bytecodes' }
LLVMAOTOfflineParityTest >> m5ByteDivToF64Bc [

	^ #[ 64 114 210 81 245 3 67 66 100 239 17 65 67 64 67 112 32 105 113 216 67 81 96 211 225 255 237 234 216 65 92 ]
]

{ #category : 'fixtures - M5 bytecodes' }
LLVMAOTOfflineParityTest >> m5ByteDivToF64PushIntBc [

	^ #[ 64 114 210 81 245 3 67 66 100 239 18 65 67 64 67 112 232 2 105 113 216 67 81 96 211 225 255 237 233 216 65 92 ]
]

{ #category : 'fixtures - M5 bytecodes' }
LLVMAOTOfflineParityTest >> m5ByteOvfStoreBc [

	^ #[ 64 114 210 81 245 3 67 66 100 239 17 65 67 64 67 112 81 96 113 216 67 81 96 211 225 255 237 234 216 65 92 ]
]

{ #category : 'fixtures - M5 bytecodes' }
LLVMAOTOfflineParityTest >> m5F32PutInt3ToF64Bc [

	^ #[ 64 114 210 81 245 3 67 66 100 239 17 65 67 64 67 232 3 113 113 216 67 81 96 211 225 255 237 234 216 65 92 ]
]

{ #category : 'fixtures - M5 bytecodes' }
LLVMAOTOfflineParityTest >> m5F32PutLitToF64Bc [

	^ #[ 64 114 210 81 245 3 67 66 100 239 16 65 67 64 67 32 113 113 216 67 81 96 211 225 255 237 235 216 65 92 ]
]

{ #category : 'fixtures - M5 bytecodes' }
LLVMAOTOfflineParityTest >> m5F32PutOneToF64Bc [

	^ #[ 64 114 210 81 245 3 67 66 100 239 16 65 67 64 67 81 113 113 216 67 81 96 211 225 255 237 235 216 65 92 ]
]

{ #category : 'fixtures - M5 bytecodes' }
LLVMAOTOfflineParityTest >> m5F64AxpyBc [

	^ #[ 81 245 4 68 67 100 239 21 66 68 64 68 112 65 104 66 68 112 96 113 216 68 81 96 212 225 255 237 230 216 66 92 ]
]

{ #category : 'fixtures - M5 bytecodes' }
LLVMAOTOfflineParityTest >> m5F64DivBc [

	^ #[ 64 114 211 81 245 4 68 67 100 239 17 66 68 64 68 112 65 105 113 216 68 81 96 212 225 255 237 234 216 66 92 ]
]

{ #category : 'fixtures - M5 bytecodes' }
LLVMAOTOfflineParityTest >> m5F64ReluFloatZeroBc [

	^ #[ 64 114 210 81 245 3 67 66 100 239 23 65 67 64 67 112 32 99 195 64 67 112 176 32 113 216 67 81 96 211 225 255 237 228 216 65 92 ]
]

{ #category : 'fixtures - M5 bytecodes' }
LLVMAOTOfflineParityTest >> m5F64ReluIntZeroBc [

	^ #[ 64 114 210 81 245 3 67 66 100 239 23 65 67 64 67 112 32 99 195 64 67 112 176 80 113 216 67 81 96 211 225 255 237 228 216 65 92 ]
]

{ #category : 'fixtures - M5 bytecodes' }
LLVMAOTOfflineParityTest >> m5F64SumBc [

	^ #[ 32 209 64 114 210 81 245 3 67 66 100 239 14 65 64 67 112 96 209 67 81 96 211 225 255 237 237 216 65 92 ]
]

{ #category : 'fixtures - M5 bytecodes' }
LLVMAOTOfflineParityTest >> m5F64VarDivBc [

	^ #[ 64 114 211 81 245 4 68 67 100 239 19 66 68 64 68 112 65 68 112 105 113 216 68 81 96 212 225 255 237 232 216 66 92 ]
]

{ #category : 'fixtures - M5 bytecodes' }
LLVMAOTOfflineParityTest >> m5FAddBc [

	^ #[ 64 114 211 81 245 4 68 67 100 239 19 66 68 64 68 112 65 68 112 96 113 216 68 81 96 212 225 255 237 232 216 66 92 ]
]

{ #category : 'fixtures - M5 bytecodes' }
LLVMAOTOfflineParityTest >> m5FScaleBc [

	^ #[ 64 114 211 81 245 4 68 67 100 239 17 66 68 64 68 112 65 104 113 216 68 81 96 212 225 255 237 234 216 66 92 ]
]

{ #category : 'fixtures - M5 bytecodes' }
LLVMAOTOfflineParityTest >> m5IntSumBc [

	^ #[ 80 209 64 114 210 81 245 3 67 66 100 239 14 65 64 67 112 96 209 67 81 96 211 225 255 237 237 216 65 92 ]
]

{ #category : 'fixtures - M5 bytecodes' }
LLVMAOTOfflineParityTest >> m5IntXorBc [

	^ #[ 64 114 211 81 245 4 68 67 100 239 19 66 68 64 68 112 65 68 112 144 113 216 68 81 96 212 225 255 237 232 216 66 92 ]
]

{ #category : 'fixtures - M5 bytecodes' }
LLVMAOTOfflineParityTest >> m5RawSwapBc [
	"lim := a size. i := 1. [i <= lim] whileTrue: [t := a at: i. a at: i put: (b at: i). b at: i put: t. i := i + 1]. ^ a (args=2, temps=5)"

	^ #[ 64 114 210 81 211 67 66 100 239 24 64 67 112 212 64 67 65 67 112 113 216 65 67 68 113 216 67 81 96 211 225 255 237 227 64 92 ]
]

{ #category : 'fixtures - M5 bytecodes' }
LLVMAOTOfflineParityTest >> m5SizeOnlySumBc [

	^ #[ 80 211 81 245 4 68 66 100 239 19 67 64 68 112 65 114 32 110 110 96 211 68 81 96 212 225 255 237 232 216 67 92 ]
]

{ #category : 'fixtures - M7 bytecodes' }
LLVMAOTOfflineParityTest >> hilbertProfileEntry [
	"Self-contained RTPackedTreeCollection>>#hilbertX:y: entry from aot_batteries_m6.json."

	^ self
		  makeEntryNamed: 'RTPackedTreeCollection>>#hilbertX:y:'
		  id: 'm013_RTPackedTreeCollection_hilbertX_y'
		  bytecodes: #[ 64 210 65 211 80 212 32 213 69 80 99 239 73 66 69 110 80 99 193 81 176 80 214 67 69 110 80 99 193 81 176 80 215 68 69 69 104 33 70 104 71 146 104 96 212 71 80 102 239 26 70 81 102 239 10 35 66 97 210 35 67 97 245 3 176 79 216 66 242 8 67 210 72 245 3 176 79 216 69 36 109 213 225 255 237 178 68 92 ]
		  numArgs: 2
		  numTemps: 9
		  numLiterals: 10
		  extra: (Dictionary new
				   at: 'specializations'
				   put: { (Dictionary new
						    at: 'types' put: (Dictionary new
								     at: '0' put: 'SmallInteger';
								     at: '1' put: 'SmallInteger';
								     yourself);
						    at: 'unroll' put: 4;
						    at: 'sources' put: #( 'p15-m8' );
						    yourself) };
				   at: 'known_send_literals' put: #( #( 2 'bitXor:' ) );
				   yourself)
]

{ #category : 'fixtures - M7 bytecodes' }
LLVMAOTOfflineParityTest >> p1BasicAtBc [
	"^ dst basicAt: idx put: (src basicAt: idx) via extSend op 234 (args=3, temps=3)"

	^ #[ 65 66 64 66 234 1 234 10 92 ]
]

{ #category : 'fixtures - M7 bytecodes' }
LLVMAOTOfflineParityTest >> p1ByteLoopBc [
	"i := 1. [i <= n] whileTrue: [dst byteAt: i put: (src byteAt: i). i := i + 1]. ^ dst (args=3, temps=4)"

	^ #[ 81 211 67 66 100 239 15 65 67 64 67 144 161 216 67 81 96 211 225 255 237 236 65 92 ]
]

{ #category : 'fixtures - M7 bytecodes' }
LLVMAOTOfflineParityTest >> p3FloatOpsBc [
	"^ ((n asFloat squared sqrt) min: (f squared)) max: f (args=2, temps=2)"

	^ #[ 64 128 129 130 65 129 147 65 148 92 ]
]

{ #category : 'fixtures - M7 bytecodes' }
LLVMAOTOfflineParityTest >> p3IntOpsBc [
	"bitXor: (lit 0), min: (lit 1), max: (lit 2), between:and: (lit 3) (args=3, temps=3)"

	^ #[ 64 65 144 66 145 64 146 216 64 65 66 163 196 65 64 66 163 92 66 92 ]
]

{ #category : 'fixtures - M7 bytecodes' }
LLVMAOTOfflineParityTest >> representativePinningEntries [
	"Self-contained M7/M8 pinning corpus covering zero-send specialized loops, reachable zero-send outer loops, FP leaves, integer leaves, >256B multi-loop methods, and send-heavy loops."

	| fzfEntry intLeafEntry fpLeafEntry hilbertOrderEntry bigIntFromEntry csvIntEntry sendHeavyLoopBc sendHeavyEntry |
	fzfEntry := self
		            makeEntryNamed: 'FzfNormalizer class>>#isPureAscii:'
		            id: 'm005_FzfNormalizer_class_isPureAscii'
		            bytecodes: #[ 64 128 239 30 64 114 209 81 245 2 66 65 100 239 17 64 66 145 34 101 192 90 79 216 66 81 96 210 225 255 237 234 216 89 79 216 64 114 211 81 245 4 68 67 100 239 18 64 68 112 131 34 101 192 90 79 216 68 81 96 212 225 255 237 233 216 89 ]
		            numArgs: 1
		            numTemps: 5
		            numLiterals: 8
		            extra: (Dictionary new
				             at: 'specializations'
				             put: { (Dictionary new
						              at: 'types' put: (Dictionary new at: '0' put: 'ByteString'; yourself);
						              at: 'unroll' put: 4;
						              yourself) };
				             at: 'known_send_literals' put: #( #( 1 'byteAt:' ) );
				             yourself).
	intLeafEntry := self
		                makeEntryNamed: 'ModernCairoStamps class>>#premultipliedWordAlpha:red:green:blue:'
		                id: 'm007_ModernCairoStamps_class_premultiplied'
		                bytecodes: #[ 64 80 100 193 80 92 79 216 64 32 101 239 20 32 33 108 65 32 146 35 108 66 32 146 36 108 67 32 146 111 111 111 92 79 216 65 64 104 37 96 32 109 212 66 64 104 37 96 32 109 213 67 64 104 37 96 32 109 214 64 33 108 68 35 108 69 36 108 70 111 111 111 92 ]
		                numArgs: 4
		                numTemps: 7
		                numLiterals: 9
		                extra: (Dictionary new
				                 at: 'specializations'
				                 put: { (Dictionary new
						                  at: 'types' put: (Dictionary new
								                   at: '0' put: 'SmallInteger';
								                   at: '1' put: 'SmallInteger';
								                   at: '2' put: 'SmallInteger';
								                   at: '3' put: 'SmallInteger';
								                   yourself);
						                  yourself) };
				                 at: 'known_send_literals' put: #( #( 2 'min:' ) );
				                 yourself).
	fpLeafEntry := self
		               makeEntryNamed: 'ModernCairoStamps class>>#segmentDistanceX:y:x1:y1:x2:y2:'
		               id: 'm009_ModernCairoStamps_class_segmentDistance'
		               bytecodes: #[ 68 66 97 214 69 67 97 215 64 66 97 242 8 65 67 97 242 9 70 70 104 71 71 104 96 242 10 74 32 100 194 33 237 13 72 70 104 73 71 104 96 74 105 34 147 33 148 242 11 66 75 70 104 96 242 12 67 75 71 104 96 242 13 64 229 12 97 133 65 229 13 97 133 96 134 92 ]
		               numArgs: 6
		               numTemps: 14
		               numLiterals: 10
		               extra: (Dictionary new
				                at: 'specializations'
				                put: { (Dictionary new
						                 at: 'types' put: (Dictionary new
								                  at: '0' put: 'SmallFloat64';
								                  at: '1' put: 'SmallFloat64';
								                  at: '2' put: 'SmallFloat64';
								                  at: '3' put: 'SmallFloat64';
								                  at: '4' put: 'SmallFloat64';
								                  at: '5' put: 'SmallFloat64';
								                  yourself);
						                 yourself) };
				                at: 'known_send_literals'
				                put: #( #( 3 'min:' ) #( 4 'max:' ) #( 5 'squared' ) #( 6 'sqrt' ) );
				                yourself).
	hilbertOrderEntry := self
		                     makeEntryNamed: 'RTreeCollection>>#hilbertX:y:order:'
		                     id: 'm014_RTreeCollection_hilbertX_y_order'
		                     bytecodes: #[ 64 211 65 212 81 66 108 81 97 213 80 214 81 66 81 97 108 215 71 80 99 239 75 67 71 110 80 99 193 81 176 80 242 8 68 71 110 80 99 193 81 176 80 242 9 70 71 71 104 32 72 104 73 145 104 96 214 73 80 102 239 26 72 81 102 239 10 69 67 97 211 69 68 97 245 4 176 79 216 67 242 10 68 211 74 245 4 176 79 216 71 34 108 215 225 255 237 176 70 92 ]
		                     numArgs: 3
		                     numTemps: 11
		                     numLiterals: 8
		                     extra: (Dictionary new
				                      at: 'specializations'
				                      put: { (Dictionary new
						                       at: 'types' put: (Dictionary new
								                        at: '0' put: 'SmallInteger';
								                        at: '1' put: 'SmallInteger';
								                        at: '2' put: 'SmallInteger';
								                        yourself);
						                       at: 'unroll' put: 4;
						                       yourself) };
				                      at: 'known_send_literals' put: #( #( 1 'bitXor:' ) );
				                      yourself).
	csvIntEntry := self
		               makeEntryNamed: 'SimdCSVSmalltalk>>#integer'
		               id: 'm017_SimdCSVSmalltalk_integer'
		               bytecodes: #[ 226 39 208 226 40 209 64 65 100 239 14 0 64 144 214 70 33 102 193 77 178 70 34 102 176 78 199 64 81 96 208 225 255 237 227 64 65 100 239 14 0 65 144 215 71 33 102 193 77 178 71 34 102 176 78 199 65 81 97 209 225 255 237 227 64 65 99 192 91 79 216 0 64 144 35 102 211 67 193 77 180 0 64 144 36 102 197 64 81 96 245 0 176 79 216 64 65 99 192 91 79 216 80 245 5 212 65 242 8 64 245 9 73 72 100 239 55 0 73 144 37 97 210 66 80 34 166 193 79 176 91 216 69 80 99 193 77 178 66 80 99 197 69 81 96 245 5 176 79 216 69 39 99 192 91 79 216 68 40 104 66 96 212 73 81 96 242 9 225 255 237 196 216 67 195 80 68 97 176 68 92 ]
		               numArgs: 0
		               numTemps: 10
		               numLiterals: 18
		               extra: (Dictionary new
				                at: 'aot_unroll' put: 4;
				                at: 'known_send_literals' put: #( #( 0 'basicAt:' ) #( 6 'between:and:' ) );
				                yourself).
	bigIntFromEntry := self
		                   makeEntryNamed: 'OversizedLoop>>#over256:'
		                   id: 'm015_OversizedLoop_over256'
		                   bytecodes: (ByteArray new: 250 withAll: 95) , self smiSumBc
		                   numArgs: 1
		                   numTemps: 3
		                   numLiterals: 4
		                   extra: (Dictionary new
				                    at: 'specializations'
				                    put: { (Dictionary new
						                     at: 'types' put: (Dictionary new at: '0' put: 'SmallInteger'; yourself);
						                     at: 'unroll' put: 4;
						                     yourself) };
				                    yourself).
	sendHeavyLoopBc := self loopWithSendBc.
	sendHeavyEntry := self
		                  makeEntryNamed: 'SendHeavy>>#loopWithSend:cb:'
		                  id: 'm018_SendHeavy_loopWithSend'
		                  bytecodes: sendHeavyLoopBc
		                  numArgs: 2
		                  numTemps: 4
		                  numLiterals: 4
		                  extra: (Dictionary new
				                   at: 'specializations'
				                   put: { (Dictionary new
						                    at: 'types' put: (Dictionary new at: '0' put: 'ByteArray'; yourself);
						                    at: 'unroll' put: 4;
						                    yourself) };
				                   yourself).
	^ {
		  self hilbertProfileEntry.
		  hilbertOrderEntry.
		  csvIntEntry.
		  fpLeafEntry.
		  fzfEntry.
		  intLeafEntry.
		  bigIntFromEntry.
		  sendHeavyEntry }
]

{ #category : 'helpers - builders' }
LLVMAOTOfflineParityTest >> buildM4ProfileDictionary [

	^ Dictionary new
		  at: 'format_version' put: 1;
		  at: 'methods' put: {
				  (self
					   makeEntryNamed: 'Bench>>#byteSum:'
					   id: 'm000_Bench_byteSum'
					   bytecodes: self byteSumBc
					   numArgs: 1
					   numTemps: 3
					   numLiterals: 2
					   extra: (Dictionary new
							    at: 'specializations'
							    put: {
									    (Dictionary new
										     at: 'types' put: (Dictionary new at: '0' put: 'ByteArray'; yourself);
										     at: 'unroll' put: 4;
										     at: 'vectorize' put: true;
										     at: 'sources' put: #( 'test' );
										     yourself).
									    (Dictionary new
										     at: 'types' put: (Dictionary new at: '0' put: 'Array'; yourself);
										     at: 'unroll' put: 2;
										     at: 'sources' put: #( 'test' );
										     yourself) };
							    yourself)).
				  (self
					   makeEntryNamed: 'Bench>>#smiSum:'
					   id: 'm001_Bench_smiSum'
					   bytecodes: self smiSumBc
					   numArgs: 1
					   numTemps: 3
					   numLiterals: 2
					   extra: (Dictionary new
							    at: 'specializations'
							    put: { (Dictionary new
									     at: 'types' put: (Dictionary new at: '0' put: 'SmallInteger'; yourself);
									     at: 'unroll' put: 4;
									     at: 'sources' put: #( 'test' );
									     yourself) };
							    yourself)).
				  (self
					   makeEntryNamed: 'Bench>>#nested:'
					   id: 'm002_Bench_nested'
					   bytecodes: self nestedLoopBc
					   numArgs: 1
					   numTemps: 4
					   numLiterals: 2
					   extra: (Dictionary new at: 'aot_unroll' put: 1; yourself)).
				  (self
					   makeEntryNamed: 'Bench>>#floatCalc:and:'
					   id: 'm003_Bench_floatCalc'
					   bytecodes: self floatArithBc
					   numArgs: 2
					   numTemps: 2
					   numLiterals: 2
					   extra: (Dictionary new
							    at: 'specializations'
							    put: { (Dictionary new
									     at: 'types' put: (Dictionary new
											      at: '0' put: 'SmallFloat64';
											      at: '1' put: 'SmallFloat64';
											      yourself);
									     at: 'sources' put: #( 'test' );
									     yourself) };
							    yourself)).
				  (self
					   makeEntryNamed: 'Bench>>#loopWithSend:cb:'
					   id: 'm004_Bench_loopWithSend'
					   bytecodes: self loopWithSendBc
					   numArgs: 2
					   numTemps: 4
					   numLiterals: 2
					   extra: (Dictionary new
							    at: 'specializations'
							    put: { (Dictionary new
									     at: 'types' put: (Dictionary new at: '0' put: 'ByteArray'; yourself);
									     at: 'unroll' put: 4;
									     at: 'sources' put: #( 'test' );
									     yourself) };
							    yourself)).
				  (self
					   makeEntryNamed: 'Bench>>#c1StackAlias:'
					   id: 'm005_Bench_c1StackAlias'
					   bytecodes: self c1StackAliasBc
					   numArgs: 1
					   numTemps: 1
					   numLiterals: 2
					   extra: (Dictionary new
							    at: 'specializations'
							    put: { (Dictionary new
									     at: 'types' put: (Dictionary new at: '0' put: 'ByteArray'; yourself);
									     at: 'sources' put: #( 'test' );
									     yourself) };
							    yourself)).
				  (self
					   makeEntryNamed: 'Bench>>#c1TempAliasLoop:'
					   id: 'm006_Bench_c1TempAliasLoop'
					   bytecodes: self c1TempAliasLoopBc
					   numArgs: 1
					   numTemps: 4
					   numLiterals: 2
					   extra: (Dictionary new
							    at: 'specializations'
							    put: { (Dictionary new
									     at: 'types' put: (Dictionary new at: '0' put: 'ByteArray'; yourself);
									     at: 'unroll' put: 4;
									     at: 'sources' put: #( 'test' );
									     yourself) };
							    yourself)) };
		  yourself
]

{ #category : 'helpers - builders' }
LLVMAOTOfflineParityTest >> buildM5ProfileDictionary [

	| methods vecSpec |
	vecSpec := [ :pairs |
	           | td |
	           td := Dictionary new.
	           pairs do: [ :assoc | td at: assoc key put: assoc value ].
	           Dictionary new
		           at: 'specializations'
		           put: { (Dictionary new
				            at: 'types' put: td;
				            at: 'vectorize' put: true;
				            yourself) };
		           yourself ].
	methods := OrderedCollection new.
	methods
		add: (self makeEntryNamed: 'M5>>#f32Add:and:into:' id: 'm000_f32Add' bytecodes: self m5FAddBc numArgs: 3 numTemps: 5 numLiterals: 4 extra: (vecSpec value: { '0' -> 'Float32Array'. '1' -> 'Float32Array'. '2' -> 'Float32Array' }));
		add: (self makeEntryNamed: 'M5>>#f32Scale:by:into:' id: 'm001_f32Scale' bytecodes: self m5FScaleBc numArgs: 3 numTemps: 5 numLiterals: 4 extra: (vecSpec value: { '0' -> 'Float32Array'. '1' -> 'SmallFloat64'. '2' -> 'Float32Array' }));
		add: (self makeEntryNamed: 'M5>>#f64Add:and:into:' id: 'm002_f64Add' bytecodes: self m5FAddBc numArgs: 3 numTemps: 5 numLiterals: 4 extra: (vecSpec value: { '0' -> 'Float64Array'. '1' -> 'Float64Array'. '2' -> 'Float64Array' }));
		add: (self makeEntryNamed: 'M5>>#f64Axpy:a:y:n:' id: 'm003_f64Axpy' bytecodes: self m5F64AxpyBc numArgs: 4 numTemps: 5 numLiterals: 4 extra: (vecSpec value: { '0' -> 'Float64Array'. '1' -> 'SmallFloat64'. '2' -> 'Float64Array'. '3' -> 'SmallInteger' }));
		add: (self makeEntryNamed: 'M5>>#f64Div:by:into:' id: 'm004_f64Div' bytecodes: self m5F64DivBc numArgs: 3 numTemps: 5 numLiterals: 4 extra: (vecSpec value: { '0' -> 'Float64Array'. '1' -> 'SmallFloat64'. '2' -> 'Float64Array' }));
		add: (self makeEntryNamed: 'M5>>#wordXor:and:into:' id: 'm005_wordXor' bytecodes: self m5IntXorBc numArgs: 3 numTemps: 5 numLiterals: 4 extra: (vecSpec value: { '0' -> 'WordArray'. '1' -> 'WordArray'. '2' -> 'WordArray' }));
		add: (self makeEntryNamed: 'M5>>#wordSum:' id: 'm006_wordSum' bytecodes: self m5IntSumBc numArgs: 1 numTemps: 4 numLiterals: 4 extra: (vecSpec value: { '0' -> 'WordArray' }));
		add: (self makeEntryNamed: 'M5>>#byteXor:and:into:' id: 'm007_byteXor' bytecodes: self m5IntXorBc numArgs: 3 numTemps: 5 numLiterals: 4 extra: (vecSpec value: { '0' -> 'ByteArray'. '1' -> 'ByteArray'. '2' -> 'ByteArray' }));
		add: (self makeEntryNamed: 'M5>>#byteCount:target:' id: 'm008_byteCount' bytecodes: self m5ByteCountBc numArgs: 2 numTemps: 5 numLiterals: 4 extra: (vecSpec value: { '0' -> 'ByteArray'. '1' -> 'SmallInteger' }));
		add: (self makeEntryNamed: 'M5>>#byteSum:' id: 'm009_byteSum' bytecodes: self m5IntSumBc numArgs: 1 numTemps: 4 numLiterals: 4 extra: (vecSpec value: { '0' -> 'ByteArray' }));
		add: (self makeEntryNamed: 'M5>>#f64Sum:' id: 'm010_f64Sum_reject' bytecodes: self m5F64SumBc numArgs: 1 numTemps: 4 numLiterals: 4 extra: (vecSpec value: { '0' -> 'Float64Array' }));
		add: (self makeEntryNamed: 'M5>>#byteOvf:into:' id: 'm011_byteOvf_reject' bytecodes: self m5ByteOvfStoreBc numArgs: 2 numTemps: 4 numLiterals: 4 extra: (vecSpec value: { '0' -> 'ByteArray'. '1' -> 'ByteArray' }));
		add: (self makeEntryNamed: 'M5>>#f64VarDiv:by:into:' id: 'm012_f64VarDiv_reject' bytecodes: self m5F64VarDivBc numArgs: 3 numTemps: 5 numLiterals: 4 extra: (vecSpec value: { '0' -> 'Float64Array'. '1' -> 'Float64Array'. '2' -> 'Float64Array' }));
		add: (self makeEntryNamed: 'M5>>#byteDivCmp:' id: 'm013_byteDivCmp_reject' bytecodes: self m5ByteDivCmpBc numArgs: 1 numTemps: 4 numLiterals: 4 extra: (vecSpec value: { '0' -> 'ByteArray' }));
		add: (self makeEntryNamed: 'M5>>#byteDivCmpPushInt:' id: 'm014_byteDivCmpPushInt_reject' bytecodes: self m5ByteDivCmpPushIntBc numArgs: 1 numTemps: 4 numLiterals: 4 extra: (vecSpec value: { '0' -> 'ByteArray' }));
		add: (self makeEntryNamed: 'M5>>#byteDivToF64:into:' id: 'm015_byteDivToF64_reject' bytecodes: self m5ByteDivToF64Bc numArgs: 2 numTemps: 4 numLiterals: 4 extra: (vecSpec value: { '0' -> 'ByteArray'. '1' -> 'Float64Array' }));
		add: (self makeEntryNamed: 'M5>>#byteDivToF64PushInt:into:' id: 'm016_byteDivToF64PushInt_reject' bytecodes: self m5ByteDivToF64PushIntBc numArgs: 2 numTemps: 4 numLiterals: 4 extra: (vecSpec value: { '0' -> 'ByteArray'. '1' -> 'Float64Array' }));
		add: (self makeEntryNamed: 'M5>>#f64ReluIntZero:into:' id: 'm017_f64ReluIntZero_reject' bytecodes: self m5F64ReluIntZeroBc numArgs: 2 numTemps: 4 numLiterals: 4 extra: (vecSpec value: { '0' -> 'Float64Array'. '1' -> 'Float64Array' }));
		add: (self makeEntryNamed: 'M5>>#f32PutInt3ToF64:into:' id: 'm018_f32PutInt3ToF64_reject' bytecodes: self m5F32PutInt3ToF64Bc numArgs: 2 numTemps: 4 numLiterals: 4 extra: (vecSpec value: { '0' -> 'Float32Array'. '1' -> 'Float64Array' }));
		add: (self makeEntryNamed: 'M5>>#f32PutOneToF64:into:' id: 'm019_f32PutOneToF64_reject' bytecodes: self m5F32PutOneToF64Bc numArgs: 2 numTemps: 4 numLiterals: 4 extra: (vecSpec value: { '0' -> 'Float32Array'. '1' -> 'Float64Array' }));
		add: (self makeEntryNamed: 'M5>>#f32PutLitToF64:into:' id: 'm020_f32PutLitToF64_strict' bytecodes: self m5F32PutLitToF64Bc numArgs: 2 numTemps: 4 numLiterals: 4 extra: (vecSpec value: { '0' -> 'Float32Array'. '1' -> 'Float64Array' }));
		add: (self makeEntryNamed: 'M5>>#f64ReluFloatZero:into:' id: 'm021_f64ReluFloatZero' bytecodes: self m5F64ReluFloatZeroBc numArgs: 2 numTemps: 4 numLiterals: 4 extra: (vecSpec value: { '0' -> 'Float64Array'. '1' -> 'Float64Array' }));
		add: (self makeEntryNamed: 'M5>>#sizeOnlySum:sz:n:' id: 'm022_sizeOnlySum' bytecodes: self m5SizeOnlySumBc numArgs: 3 numTemps: 5 numLiterals: 4 extra: (vecSpec value: { '0' -> 'ByteArray'. '1' -> 'ByteArray'. '2' -> 'SmallInteger' }));
		add: (self makeEntryNamed: 'M5>>#rawSwap:with:' id: 'm023_rawSwap' bytecodes: self m5RawSwapBc numArgs: 2 numTemps: 5 numLiterals: 4 extra: (vecSpec value: { '0' -> 'Float64Array'. '1' -> 'Float64Array' })).
	^ Dictionary new
		  at: 'format_version' put: 1;
		  at: 'methods' put: methods asArray;
		  yourself
]

{ #category : 'helpers - builders' }
LLVMAOTOfflineParityTest >> makeEntryNamed: aName id: anId bytecodes: aByteCollection numArgs: numArgs numTemps: numTemps numLiterals: numLits extra: extraDictOrNil [

	| bcArr hdInt entry |
	bcArr := aByteCollection asArray.
	hdInt := self makeHeaderOopArgs: numArgs temps: numTemps literals: numLits.
	entry := Dictionary new
		         at: 'id' put: anId;
		         at: 'name' put: aName;
		         at: 'header_oop' put: (LLVMAOTRuntimeABI hex64: hdInt);
		         at: 'num_args' put: numArgs;
		         at: 'num_temps' put: numTemps;
		         at: 'num_literals' put: numLits;
		         at: 'bc_start' put: (hdInt bitAnd: 16r3FFF8) + 16;
		         at: 'bc_len' put: bcArr size;
		         at: 'fnv1a_64'
		         put: (LLVMAOTRuntimeABI hex64: (LLVMAOTRuntimeABI fnv1a64ForHeaderOop: hdInt bytecodes: aByteCollection asByteArray));
		         at: 'bytecodes' put: bcArr;
		         yourself.
	extraDictOrNil ifNotNil: [
		extraDictOrNil keysAndValuesDo: [ :k :v | entry at: k put: v ] ].
	^ entry
]

{ #category : 'helpers - builders' }
LLVMAOTOfflineParityTest >> makeHeaderOopArgs: numArgs temps: numTemps literals: numLits [

	^ ((((1 bitShift: 63)
		     bitOr: ((numArgs bitAnd: 16rF) bitShift: 27))
		    bitOr: ((numTemps bitAnd: 16r3F) bitShift: 21))
		   bitOr: ((numLits bitAnd: 16r7FFF) bitShift: 3))
		  bitOr: 1
]

{ #category : 'helpers - builders' }
LLVMAOTOfflineParityTest >> makeValidNopReturnSelfBytecodesOfLength: lengthInt [

	| ba |
	self assert: lengthInt >= 1.
	ba := ByteArray new: lengthInt withAll: 95.
	ba at: lengthInt put: 88.
	^ ba
]

{ #category : 'helpers - builders' }
LLVMAOTOfflineParityTest >> assertSchemaError: aBlock [
	"Verify `aBlock` signals a schema/validation/cap `Error` and explicitly deny accidental MNU or SubscriptOutOfBounds crashes."

	| caught |
	caught := nil.
	aBlock
		on: Error
		do: [ :ex |
			self
				deny: ((ex isKindOf: MessageNotUnderstood) or: [ ex isKindOf: SubscriptOutOfBounds ])
				description: 'Unexpected crash exception instead of validation Error: ' , ex description.
			caught := ex ].
	self assert: caught notNil description: 'Expected validation Error to be signaled, but block succeeded'.
	^ caught
]

{ #category : 'helpers - builders' }
LLVMAOTOfflineParityTest >> dumpTestIR: irString named: fileName [

	| dumpDirPath dirRef fileRef |
	dumpDirPath := OSEnvironment current at: 'AOT_TEST_DUMP_DIR' ifAbsent: [ nil ].
	(dumpDirPath isNil or: [ dumpDirPath isEmpty ]) ifTrue: [ ^ self ].
	dirRef := dumpDirPath asFileReference.
	dirRef ensureCreateDirectory.
	fileRef := dirRef / fileName.
	fileRef ensureDelete.
	fileRef writeStreamEncoded: 'utf8' do: [ :ws | ws nextPutAll: irString ]
]

{ #category : 'helpers - builders' }
LLVMAOTOfflineParityTest >> pharoVmRepoRootForEnvValue: envVal workingDirectory: wdRef [

	(envVal notNil and: [ envVal isNotEmpty ]) ifTrue: [
		| ref |
		ref := envVal asFileReference.
		(ref / 'src' / 'llvmir' / 'src' / 'runtime_bridge.inc') exists ifFalse: [
			self fail:
				'PHARO_VM_REPO_ROOT does not contain src/llvmir/src/runtime_bridge.inc: ' , envVal ].
		^ ref ].
	#( '.' '..' '../../..' '../pharo-vm' '../../pharo-vm' ) do: [ :rel |
		| cand |
		cand := wdRef resolve: rel.
		(cand / 'src' / 'llvmir' / 'src' / 'runtime_bridge.inc') exists ifTrue: [ ^ cand ] ].
	^ nil
]

{ #category : 'helpers - builders' }
LLVMAOTOfflineParityTest >> pharoVmRepoRootOrNil [

	^ self
		  pharoVmRepoRootForEnvValue: (OSEnvironment current at: 'PHARO_VM_REPO_ROOT' ifAbsent: [ nil ])
		  workingDirectory: FileLocator workingDirectory asFileReference
]

{ #category : 'helpers - IR parser & verifier' }
LLVMAOTOfflineParityTest >> assertGuardChainFrom: startBlock toPass: passBlock andFail: failBlock inFunction: fnDict loadsAll: requiredPtrTokens description: descString [

	| blocks succs visited work exitTargets |
	blocks := fnDict at: #blocks.
	succs := self buildCFGForFunction: fnDict.
	self
		assert: (blocks includesKey: startBlock)
		description: descString , ': missing guard start block ' , startBlock.
	visited := Set new.
	work := OrderedCollection with: startBlock.
	exitTargets := Set new.

	[ work isEmpty ] whileFalse: [
		| cur |
		cur := work removeLast.
		(visited includes: cur) ifFalse: [
			self
				assert: (blocks includesKey: cur)
				description: descString , ': missing guard block ' , cur.
			visited add: cur.
			(succs at: cur ifAbsent: [ #(  ) ]) do: [ :dst |
				(dst = passBlock or: [ dst = failBlock ])
					ifTrue: [ exitTargets add: dst ]
					ifFalse: [ work add: dst ] ] ] ].

	self
		assert: exitTargets = (Set with: passBlock with: failBlock)
		description: descString , ': guard chain exits ' , exitTargets asArray printString
			, ' must equal exactly {' , passBlock , ', ' , failBlock , '}'.

	requiredPtrTokens do: [ :tok |
		self
			assertSameBlockTypeGuardForLoadToken: tok
			inBlocks: visited
			function: fnDict
			failBlock: failBlock
			description: descString ]
]

{ #category : 'helpers - IR parser & verifier' }
LLVMAOTOfflineParityTest >> assertSameBlockTypeGuardForLoadToken: loadToken inBlocks: guardBlockNames function: fnDict failBlock: failBlock description: descString [

	| blocks matched |
	blocks := fnDict at: #blocks.
	matched := false.
	guardBlockNames do: [ :bName |
		| insns |
		insns := (blocks at: bName) collect: [ :ln | self stripTrailingDbgFrom: ln ].
		insns withIndexDo: [ :ins :loadIdx |
			((ins includesSubstring: loadToken) and: [ ins includesSubstring: ' = load i64, ' ]) ifTrue: [
				| valReg tagReg cmpReg termLine isHeapPtrGuard |
				valReg := (ins copyFrom: 1 to: (ins indexOf: $=) - 1) trimBoth.
				tagReg := nil.
				cmpReg := nil.
				isHeapPtrGuard := false.
				loadIdx + 1 to: insns size do: [ :j |
					| nxt |
					nxt := insns at: j.
					(tagReg isNil and: [
						 (nxt includesSubstring: ' = and i64 ' , valReg , ', 7') or: [
							 nxt includesSubstring: ' = and i64 ' , valReg , ', 1' ] ]) ifTrue: [
						tagReg := (nxt copyFrom: 1 to: (nxt indexOf: $=) - 1) trimBoth.
						isHeapPtrGuard := nxt endsWith: ', 7' ].
					(tagReg notNil and: [
						 cmpReg isNil and: [
							 (nxt includesSubstring: ' = icmp eq i64 ' , tagReg , ', ') or: [
								 nxt includesSubstring: ' = icmp ne i64 ' , tagReg , ', ' ] ] ]) ifTrue: [
						cmpReg := (nxt copyFrom: 1 to: (nxt indexOf: $=) - 1) trimBoth.
						(nxt endsWith: ', 0') ifFalse: [ isHeapPtrGuard := false ] ] ].
				termLine := insns last.
				(tagReg notNil and: [
					 cmpReg notNil and: [
						 (termLine beginsWith: 'br i1 ' , cmpReg , ', label %') and: [
							 termLine includesSubstring: 'label %' , failBlock ] ] ]) ifTrue: [
					isHeapPtrGuard
						ifTrue: [
							| targets hdrBlkName hdrInsns hasHdr32 hasCiMask hasCiCmp |
							targets := self extractLabelTargetsFromLine: termLine.
							hdrBlkName := targets first.
							(guardBlockNames includes: hdrBlkName) ifTrue: [
								hdrInsns := (blocks at: hdrBlkName) collect: [ :ln | self stripTrailingDbgFrom: ln ].
								hasHdr32 := hdrInsns anySatisfy: [ :h | h includesSubstring: ' = load i32, ptr ' ].
								hasCiMask := hdrInsns anySatisfy: [ :h | h includesSubstring: ', 4194303' ].
								hasCiCmp := hdrInsns anySatisfy: [ :h | h includesSubstring: ' = icmp eq i32 ' ].
								(hasHdr32 and: [
									 hasCiMask and: [
										 hasCiCmp and: [ hdrInsns last beginsWith: 'br i1 ' ] ] ]) ifTrue: [
									matched := true ] ] ]
						ifFalse: [ matched := true ] ] ] ] ].
	self
		assert: matched
		description: descString , ': missing same-block load + tag/class icmp + condBr guard for ' , loadToken
]

{ #category : 'helpers - IR parser & verifier' }
LLVMAOTOfflineParityTest >> buildPredecessorsFromCFG: succsDict blockOrder: blockOrder [

	| preds |
	preds := Dictionary new.
	blockOrder do: [ :b | preds at: b put: OrderedCollection new ].
	blockOrder do: [ :src |
		(succsDict at: src ifAbsent: [ #(  ) ]) do: [ :dst |
			(preds at: dst ifAbsentPut: [ OrderedCollection new ]) add: src ] ].
	preds keys do: [ :k | preds at: k put: (preds at: k) asArray ].
	^ preds
]

{ #category : 'helpers - IR parser & verifier' }
LLVMAOTOfflineParityTest >> isBoundedStripMinedInnerLoopBlock: blkName inFunction: fnDict succs: succsDict preds: predsDict directSafepoints: directSpSet [
	"Port of `verify_ir.py:_is_bounded_strip_mined_inner_loop`: verify `blkName` is a single-block
	loop with `phi i64 [ 0, %outer ]`, `add nuw nsw i64 %k, 1`, `icmp ult i64 %kn, %chunk`,
	zero calls/volatile/fast-math, `%chunk <= 256` (`icmp ugt ..., 256` + `select ..., i64 256, ...`)
	in `%outer`, and exit reaching a verified direct safepoint block."

	| blkSuccs exits exitBlk extPreds outerBlk fastMathWords insns kVar knVar hasInc chunkVar cmpVar termTargets outerInsns gtVar remVar hasSel |
	blkSuccs := succsDict at: blkName ifAbsent: [ #(  ) ].
	(blkSuccs includes: blkName) ifFalse: [ ^ false ].
	exits := blkSuccs reject: [ :d | d = blkName ].
	exits size = 1 ifFalse: [ ^ false ].
	exitBlk := exits first.
	extPreds := (predsDict at: blkName ifAbsent: [ #(  ) ]) reject: [ :p | p = blkName ].
	extPreds size = 1 ifFalse: [ ^ false ].
	outerBlk := extPreds first.

	fastMathWords := #( 'fast' 'contract' 'reassoc' 'nnan' 'ninf' 'nsz' 'arcp' 'afn' ).
	insns := ((fnDict at: #blocks) at: blkName) collect: [ :ln | self stripTrailingDbgFrom: ln ].
	insns do: [ :ins |
		(self lineHasWordToken: 'call' in: ins) ifTrue: [ ^ false ].
		(self lineHasWordToken: 'volatile' in: ins) ifTrue: [ ^ false ].
		(fastMathWords anySatisfy: [ :fm | self lineHasWordToken: fm in: ins ]) ifTrue: [ ^ false ] ].

	kVar := nil.
	knVar := nil.
	insns do: [ :ins |
		(kVar isNil and: [ ins includesSubstring: ' = phi i64 ' ]) ifTrue: [
			| needle0 pos2 close2 seg2 comma2 |
			needle0 := '[ 0, %' , outerBlk , ' ], [ '.
			(ins includesSubstring: needle0) ifTrue: [
				kVar := (ins copyFrom: 1 to: (ins indexOf: $=) - 1) trimBoth.
				pos2 := (ins findString: needle0) + needle0 size.
				close2 := ins indexOf: $] startingAt: pos2.
				close2 > pos2 ifTrue: [
					seg2 := ins copyFrom: pos2 to: close2 - 1.
					comma2 := seg2 indexOf: $,.
					(comma2 > 1 and: [
						 (seg2 copyFrom: comma2 + 1 to: seg2 size) trimBoth = ('%' , blkName) ]) ifTrue: [
						knVar := (seg2 copyFrom: 1 to: comma2 - 1) trimBoth ] ] ] ] ].
	(kVar isNil or: [ knVar isNil ]) ifTrue: [ ^ false ].

	hasInc := insns anySatisfy: [ :ins |
		          ins = (knVar , ' = add nuw nsw i64 ' , kVar , ', 1') ].
	hasInc ifFalse: [ ^ false ].

	chunkVar := nil.
	cmpVar := nil.
	insns do: [ :ins |
		| prefix |
		prefix := ' = icmp ult i64 ' , knVar , ', '.
		(chunkVar isNil and: [ ins includesSubstring: prefix ]) ifTrue: [
			| pIdx |
			pIdx := ins findString: prefix.
			cmpVar := (ins copyFrom: 1 to: pIdx - 1) trimBoth.
			chunkVar := (ins copyFrom: pIdx + prefix size to: ins size) trimBoth ] ].
	(chunkVar isNil or: [ cmpVar isNil ]) ifTrue: [ ^ false ].
	(insns last beginsWith: 'br i1 ' , cmpVar , ', ') ifFalse: [ ^ false ].
	termTargets := self extractLabelTargetsFromLine: insns last.
	(termTargets size = 2 and: [
		 termTargets first = blkName and: [ termTargets second = exitBlk ] ]) ifFalse: [ ^ false ].

	outerInsns := ((fnDict at: #blocks) at: outerBlk ifAbsent: [ ^ false ]) collect: [ :ln |
		              self stripTrailingDbgFrom: ln ].
	gtVar := nil.
	remVar := nil.
	outerInsns do: [ :ins |
		| midPos |
		midPos := ins findString: ' = icmp ugt i64 '.
		(gtVar isNil and: [ midPos > 0 and: [ ins endsWith: ', 256' ] ]) ifTrue: [
			gtVar := (ins copyFrom: 1 to: midPos - 1) trimBoth.
			remVar := (ins copyFrom: midPos + 16 to: ins size - 5) trimBoth ] ].
	(gtVar isNil or: [ remVar isNil ]) ifTrue: [ ^ false ].

	hasSel := outerInsns anySatisfy: [ :ins |
		          ins = (chunkVar , ' = select i1 ' , gtVar , ', i64 256, i64 ' , remVar) ].
	hasSel ifFalse: [ ^ false ].

	(directSpSet includes: exitBlk) ifTrue: [ ^ true ].
	^ (succsDict at: exitBlk ifAbsent: [ #(  ) ]) anySatisfy: [ :d | directSpSet includes: d ]
]

{ #category : 'helpers - IR parser & verifier' }
LLVMAOTOfflineParityTest >> stripTrailingDbgFrom: rawLine [

	| dbgIdx |
	dbgIdx := rawLine findString: ', !dbg !'.
	^ dbgIdx > 0
		  ifTrue: [ (rawLine copyFrom: 1 to: dbgIdx - 1) trimRight ]
		  ifFalse: [ rawLine ]
]

{ #category : 'helpers - IR parser & verifier' }
LLVMAOTOfflineParityTest >> assertValidAotFunction: fnDict target: targetSym address32: addr32Bool debugInfo: dbgBool metadataMap: mdMap [

	| fnName blocks blockOrder isWasm succs preds rawDirectSp stripMinedSp directSp periodicSp safepointBlocks |
	fnName := fnDict at: #name.
	blocks := fnDict at: #blocks.
	blockOrder := fnDict at: #blockOrder.
	isWasm := targetSym == #wasm64.

	dbgBool ifTrue: [
		self
			assert: ((fnDict at: #header) includesSubstring: ' !dbg !')
			description: '@' , fnName , ' missing !dbg subprogram attachment' ].

	blockOrder do: [ :blk |
		| insns |
		insns := blocks at: blk.
		insns withIndexDo: [ :ins :idx |
			self
				deny: ((ins beginsWith: 'ret i64 15') and: [
					 ins size = 10 or: [ (ins at: 11) isDigit not ] ])
				description: 'Forbidden ret i64 15 in @' , fnName , ':' , blk.
			isWasm
				ifTrue: [
					self
						deny: (ins includesSubstring: 'load volatile ptr')
						description: 'Unexpected volatile stackLimit load on Wasm in @' , fnName ]
				ifFalse: [
					self
						deny: (ins includesSubstring: 'load ptr, ptr %vm_limp')
						description: 'Non-volatile %vm_limp load on native target in @' , fnName ].
			((ins includesSubstring: '= call i32 @llvmir_rt_aot_events(') or: [
				 ins includesSubstring: '= call preserve_mostcc i32 @llvmir_rt_aot_events(' ]) ifTrue: [
				| eqPos reg checked hi |
				eqPos := ins indexOf: $=.
				reg := (ins copyFrom: 1 to: eqPos - 1) trimBoth.
				checked := false.
				hi := (idx + 4) min: insns size.
				idx + 1 to: hi do: [ :j |
					| nxt |
					nxt := insns at: j.
					((nxt includesSubstring: 'icmp ne i32 ' , reg , ', 0') or: [
						 nxt includesSubstring: 'icmp eq i32 ' , reg , ', 0' ]) ifTrue: [
						checked := true ] ].
				self
					assert: checked
					description: '@llvmir_rt_aot_events result ' , reg , ' not checked against 0 in @' , fnName ] ] ].

	(isWasm and: [ addr32Bool ]) ifTrue: [
		| allText |
		allText := String streamContents: [ :s |
			           blockOrder do: [ :b |
				           (blocks at: b) do: [ :ln | s nextPutAll: ln; lf ] ] ].
		(allText includesSubstring: 'inttoptr i64 ') ifTrue: [
			self
				assert: ((allText includesSubstring: ' = trunc i64 ') and: [
					 allText includesSubstring: ' = zext i32 ' ])
				description: 'Expected --address32 trunc+zext address narrowing in @' , fnName ] ].

	succs := self buildCFGForFunction: fnDict.
	rawDirectSp := (blockOrder select: [ :b |
		                self isSafepointGuardedBlock: b inFunction: fnDict isWasm: isWasm ]) asSet.
	preds := self buildPredecessorsFromCFG: succs blockOrder: blockOrder.
	stripMinedSp := (blockOrder select: [ :b |
		                 self
			                 isBoundedStripMinedInnerLoopBlock: b
			                 inFunction: fnDict
			                 succs: succs
			                 preds: preds
			                 directSafepoints: rawDirectSp ]) asSet.
	directSp := rawDirectSp union: stripMinedSp.
	periodicSp := (blockOrder select: [ :b |
		               self
			               isPeriodicSafepointGateBlock: b
			               inFunction: fnDict
			               succs: succs
			               directSafepoints: directSp ]) asSet.
	safepointBlocks := directSp union: periodicSp.
	self
		assertZeroUnguardedCyclesIn: fnDict
		succs: succs
		excluding: safepointBlocks
]

{ #category : 'helpers - IR parser & verifier' }
LLVMAOTOfflineParityTest >> assertValidFunctionCFGAndPhiPlacement: fnDict maxMetadataId: maxMdId [

	| fnName blocks blockOrder blockSet succs |
	fnName := fnDict at: #name.
	blocks := fnDict at: #blocks.
	blockOrder := fnDict at: #blockOrder.
	self assert: blockOrder isNotEmpty description: '@' , fnName , ' has 0 basic blocks'.
	blockSet := blockOrder asSet.
	self assert: blockSet size equals: blockOrder size.

	blockOrder do: [ :blk |
		| insns seenNonPhi lastIns |
		insns := blocks at: blk.
		self assert: insns isNotEmpty description: '@' , fnName , ':' , blk , ' is empty'.
		seenNonPhi := false.
		insns do: [ :ins |
			| isPhi |
			isPhi := ins includesSubstring: ' = phi '.
			isPhi
				ifTrue: [
					self
						deny: seenNonPhi
						description: 'Non-top phi node in @' , fnName , ':' , blk , ' -> ' , ins.
					(self extractPhiPredecessorsFrom: ins) do: [ :pred |
						self
							assert: (blockSet includes: pred)
							description: 'Undefined phi predecessor %' , pred , ' in @' , fnName , ':' , blk ] ]
				ifFalse: [ seenNonPhi := true ].
			(self extractMetadataRefsFromLine: ins) do: [ :mdId |
				self
					assert: (mdId between: 0 and: maxMdId)
					description: 'Dangling metadata ref !' , mdId asString , ' in @' , fnName , ':' , blk ] ].
		lastIns := insns last.
		self
			assert: ((lastIns beginsWith: 'ret ')
				 or: [ (lastIns beginsWith: 'br ')
				 or: [ (lastIns beginsWith: 'switch ') or: [ lastIns beginsWith: 'unreachable' ] ] ])
			description: 'Invalid block terminator in @' , fnName , ':' , blk , ' -> ' , lastIns ].

	succs := self buildCFGForFunction: fnDict.
	succs keysAndValuesDo: [ :src :targets |
		targets do: [ :dst |
			self
				assert: (blockSet includes: dst)
				description: 'Dangling branch target %' , dst , ' from @' , fnName , ':' , src ] ]
]

{ #category : 'helpers - IR parser & verifier' }
LLVMAOTOfflineParityTest >> assertValidPass3ModuleIR: irText target: targetSym withJit: withJitBool address32: addr32Bool debugInfo: dbgBool [

	| parsed funcs mdMap maxMdId useJit declLines declSyms aotFnCount e0Count |
	self assert: (irText includesSubstring: 'source_filename = "llvmir_pass3_aot.ll"').
	self assert: (irText includesSubstring: '%struct.LLVMIRAotEntry = type { i64, i64, i32, i32, ptr, ptr, ptr }').
	self assert: (irText includesSubstring: '@llvmir_aot_table = dso_local constant [').
	self assert: (irText includesSubstring: '@llvmir_aot_table_count = dso_local constant i32 ').
	self assert: (irText includesSubstring: '@llvmir_aot_bloom = dso_local constant [16 x i64]').
	self assert: (irText includesSubstring: '@llvmir_aot_max_bclen = dso_local constant i32 ').

	targetSym == #x86_64 ifTrue: [ self assert: (irText includesSubstring: 'target triple = "x86_64-') ].
	targetSym == #aarch64 ifTrue: [
		self assert: ((irText includesSubstring: 'target triple = "aarch64-') or: [
			 irText includesSubstring: 'target triple = "arm64-' ]) ].
	targetSym == #wasm64 ifTrue: [
		self assert: (irText includesSubstring: 'target triple = "wasm64-unknown-emscripten"').
		irText lines do: [ :ln |
			| trimmed |
			trimmed := ln trimBoth.
			(trimmed beginsWith: ';') ifFalse: [
				self
					deny: (self lineHasWordToken: 'nounwind' in: trimmed)
					description: 'Forbidden nounwind on Wasm64 line: ' , ln ] ] ].

	declLines := irText lines select: [ :ln | ln beginsWith: 'declare ' ].
	declSyms := declLines collect: [ :ln |
		            | atIdx |
		            atIdx := ln indexOf: $@.
		            (ln copyFrom: atIdx to: (ln indexOf: $( startingAt: atIdx) - 1) trimBoth ].
	self assert: declSyms asSet size equals: declSyms size.

	parsed := self parsePass3ModuleIR: irText.
	funcs := parsed at: #functions.
	mdMap := parsed at: #metadata.
	mdMap isEmpty
		ifTrue: [ maxMdId := -1 ]
		ifFalse: [
			self
				assert: mdMap keys sorted asArray = (0 to: mdMap size - 1) asArray
				description: 'Metadata IDs must be contiguous 0..K-1 with zero duplicates'.
			maxMdId := mdMap size - 1.
			mdMap valuesDo: [ :mdBody |
				(self extractMetadataRefsFromLine: mdBody) do: [ :refId |
					self
						assert: (refId between: 0 and: maxMdId)
						description: 'Dangling metadata ref !' , refId asString , ' inside ' , mdBody ] ] ].

	dbgBool ifTrue: [
		self assert: (irText includesSubstring: '!llvm.dbg.cu = !{!3}').
		self assert: (irText includesSubstring: '!llvm.module.flags = !{!6, !7}').
		self assert: (irText includesSubstring: 'distinct !DICompileUnit(').
		self assert: (irText includesSubstring: 'distinct !DISubprogram(').
		self assert: (irText includesSubstring: '!DILocation(line: ') ].

	aotFnCount := 0.
	e0Count := 0.
	funcs valuesDo: [ :fnDict |
		| hdr fnName |
		hdr := fnDict at: #header.
		fnName := fnDict at: #name.
		self
			deny: (self lineHasWordToken: 'mustprogress' in: hdr)
			description: 'Forbidden function-level mustprogress on @' , fnName.
		self assertValidFunctionCFGAndPhiPlacement: fnDict maxMetadataId: maxMdId.
		(fnName beginsWith: 'llvmir_aot_fn_') ifTrue: [
			aotFnCount := aotFnCount + 1.
			self
				assertValidAotFunction: fnDict
				target: targetSym
				address32: addr32Bool
				debugInfo: dbgBool
				metadataMap: mdMap ].
		(fnName beginsWith: 'llvmir_aot_e0_') ifTrue: [
			| bodyText |
			e0Count := e0Count + 1.
			bodyText := String streamContents: [ :s |
				            (fnDict at: #blockOrder) do: [ :b |
					            ((fnDict at: #blocks) at: b) do: [ :ins | s nextPutAll: ins; lf ] ] ].
			self
				assert: (bodyText includesSubstring: ', i64 0, i64 %method)')
				description: 'Entry-0 stub @' , fnName , ' must pass i64 0 (never %tos) to @llvmir_aot_exec_e0' ] ].

	useJit := withJitBool and: [ targetSym ~~ #wasm64 ].
	useJit
		ifTrue: [ self assert: e0Count equals: aotFnCount ]
		ifFalse: [
			self assert: e0Count equals: 0.
			self deny: (irText includesSubstring: '@llvmir_aot_exec_e0').
			self deny: (irText includesSubstring: '@llvmir_rt_aot_tierup_jit').
			self deny: (irText includesSubstring: '@llvmir_aot_chunks') ].
	^ parsed
]

{ #category : 'helpers - IR parser & verifier' }
LLVMAOTOfflineParityTest >> assertZeroUnguardedCyclesIn: fnDict succs: succs excluding: guardedSet [
	"Verify removing safepoint-guarded blocks and bounded <=256 _vec_inner blocks leaves an acyclic CFG."

	| nodes inDeg queue visitedCount adj |
	nodes := ((fnDict at: #blockOrder) reject: [ :b | guardedSet includes: b ]) asSet.
	inDeg := Dictionary new.
	adj := Dictionary new.
	nodes do: [ :u |
		inDeg at: u put: 0.
		adj at: u put: OrderedCollection new ].
	nodes do: [ :u |
		(succs at: u ifAbsent: [ #(  ) ]) do: [ :v |
			(nodes includes: v) ifTrue: [
				(adj at: u) add: v.
				inDeg at: v put: (inDeg at: v) + 1 ] ] ].

	queue := OrderedCollection new.
	inDeg keysAndValuesDo: [ :u :deg | deg = 0 ifTrue: [ queue add: u ] ].
	visitedCount := 0.
	[ queue isEmpty ] whileFalse: [
		| u |
		u := queue removeFirst.
		visitedCount := visitedCount + 1.
		(adj at: u) do: [ :v |
			| nd |
			nd := (inDeg at: v) - 1.
			inDeg at: v put: nd.
			nd = 0 ifTrue: [ queue add: v ] ] ].

	self
		assert: visitedCount = nodes size
		description: 'Unguarded cycle without safepoint check in @' , (fnDict at: #name)
]

{ #category : 'helpers - IR parser & verifier' }
LLVMAOTOfflineParityTest >> buildCFGForFunction: fnDict [

	| blocks succs |
	blocks := fnDict at: #blocks.
	succs := Dictionary new.
	(fnDict at: #blockOrder) do: [ :blk |
		| insns targets |
		insns := blocks at: blk.
		targets := OrderedCollection new.
		insns do: [ :ins |
			((ins beginsWith: 'br ') or: [
				 (ins beginsWith: 'switch ') or: [ ins includesSubstring: ', label %' ] ]) ifTrue: [
				(self extractLabelTargetsFromLine: ins) do: [ :lbl |
					(targets includes: lbl) ifFalse: [ targets add: lbl ] ] ] ].
		succs at: blk put: targets asArray ].
	^ succs
]

{ #category : 'helpers - IR parser & verifier' }
LLVMAOTOfflineParityTest >> collectSubgraphBlocksFrom: startBlock stoppingAt: stopBlockSet inFunction: fnDict [

	| succs visited work ordered |
	succs := self buildCFGForFunction: fnDict.
	visited := Set new.
	ordered := OrderedCollection new.
	work := OrderedCollection with: startBlock.
	[ work isEmpty ] whileFalse: [
		| cur |
		cur := work removeFirst.
		((visited includes: cur) or: [ stopBlockSet includes: cur ]) ifFalse: [
			visited add: cur.
			ordered add: cur.
			(succs at: cur ifAbsent: [ #(  ) ]) do: [ :dst |
				((visited includes: dst) or: [ stopBlockSet includes: dst ]) ifFalse: [
					work add: dst ] ] ] ].
	^ ordered asArray
]

{ #category : 'helpers - IR parser & verifier' }
LLVMAOTOfflineParityTest >> extractLabelTargetsFromLine: anInstructionLine [

	| out idx needle n |
	out := OrderedCollection new.
	needle := 'label %'.
	n := anInstructionLine size.
	idx := 1.
	[
		idx := anInstructionLine findString: needle startingAt: idx.
		idx > 0 ] whileTrue: [
		| s e |
		s := idx + needle size.
		e := s.
		[ e <= n and: [
			| ch |
			ch := anInstructionLine at: e.
			ch isAlphaNumeric or: [ '_.$' includes: ch ] ] ] whileTrue: [ e := e + 1 ].
		e > s ifTrue: [ out add: (anInstructionLine copyFrom: s to: e - 1) ].
		idx := e ].
	^ out asArray
]

{ #category : 'helpers - IR parser & verifier' }
LLVMAOTOfflineParityTest >> extractLoopMetadataIdsTargeting: headerLabel inFunction: fnDict [

	| ids needle |
	ids := OrderedCollection new.
	needle := 'label %' , headerLabel.
	(fnDict at: #blockOrder) do: [ :blk |
		((fnDict at: #blocks) at: blk) do: [ :ins |
			((ins includesSubstring: needle) and: [ ins includesSubstring: '!llvm.loop !' ]) ifTrue: [
				| pos s e |
				pos := ins findString: '!llvm.loop !'.
				s := pos + 12.
				e := s.
				[ e <= ins size and: [ (ins at: e) isDigit ] ] whileTrue: [ e := e + 1 ].
				self assert: e > s.
				ids add: (ins copyFrom: s to: e - 1) asInteger ] ] ].
	^ ids asArray
]

{ #category : 'helpers - IR parser & verifier' }
LLVMAOTOfflineParityTest >> extractMetadataRefsFromLine: aString [

	| ids n i inQuote |
	(aString includes: $!) ifFalse: [ ^ #(  ) ].
	ids := OrderedCollection new.
	n := aString size.
	i := 1.
	inQuote := false.
	[ i <= n ] whileTrue: [
		| ch |
		ch := aString at: i.
		inQuote
			ifTrue: [
				ch = $"
					ifTrue: [ inQuote := false ]
					ifFalse: [ (ch = $\ and: [ i < n ]) ifTrue: [ i := i + 1 ] ].
				i := i + 1 ]
			ifFalse: [
				ch = $"
					ifTrue: [
						inQuote := true.
						i := i + 1 ]
					ifFalse: [
						(ch = $! and: [ i < n and: [ (aString at: i + 1) isDigit ] ])
							ifTrue: [
								| j |
								j := i + 1.
								[ j <= n and: [ (aString at: j) isDigit ] ] whileTrue: [ j := j + 1 ].
								ids add: (aString copyFrom: i + 1 to: j - 1) asInteger.
								i := j ]
							ifFalse: [ i := i + 1 ] ] ] ].
	^ ids asArray
]

{ #category : 'helpers - IR parser & verifier' }
LLVMAOTOfflineParityTest >> extractPhiPredecessorsFrom: phiLine [

	| preds idx n |
	preds := OrderedCollection new.
	n := phiLine size.
	idx := phiLine findString: '= phi '.
	idx := idx > 0
		       ifTrue: [ idx + 6 ]
		       ifFalse: [ 1 ].
	[
		idx := phiLine indexOf: $[ startingAt: idx.
		idx > 0 ] whileTrue: [
		| close rb pct s e |
		close := phiLine indexOf: $] startingAt: idx + 1.
		close = 0 ifTrue: [ ^ preds asArray ].
		rb := phiLine copyFrom: idx + 1 to: close - 1.
		pct := rb lastIndexOf: $%.
		pct > 0 ifTrue: [
			s := pct + 1.
			e := s.
			[ e <= rb size and: [
				| ch |
				ch := rb at: e.
				ch isAlphaNumeric or: [ '_.$' includes: ch ] ] ] whileTrue: [ e := e + 1 ].
			e > s ifTrue: [ preds add: (rb copyFrom: s to: e - 1) ] ].
		idx := close + 1 ].
	^ preds asArray
]

{ #category : 'helpers - IR parser & verifier' }
LLVMAOTOfflineParityTest >> isPeriodicSafepointGateBlock: blkName inFunction: fnDict succs: succsDict directSafepoints: directSpSet [
	"True iff `blkName` is a stride-256 fast-loop gate (`and i64 ..., 255` or `2040`) branching directly to a safepoint block."

	| insns hasMask256 |
	insns := (fnDict at: #blocks) at: blkName.
	hasMask256 := insns anySatisfy: [ :rawLn |
		              | ln dbgPos |
		              dbgPos := rawLn findString: ', !dbg !'.
		              ln := dbgPos > 0
			                    ifTrue: [ rawLn copyFrom: 1 to: dbgPos - 1 ]
			                    ifFalse: [ rawLn ].
		              (ln includesSubstring: 'and i64 ') and: [
			              (ln endsWith: ', 255') or: [ ln endsWith: ', 2040' ] ] ].
	hasMask256 ifFalse: [ ^ false ].
	^ (succsDict at: blkName ifAbsent: [ #(  ) ]) anySatisfy: [ :dst | directSpSet includes: dst ]
]

{ #category : 'helpers - IR parser & verifier' }
LLVMAOTOfflineParityTest >> isSafepointGuardedBlock: blkName inFunction: fnDict isWasm: isWasmBool [

	| insns |
	insns := (fnDict at: #blocks) at: blkName.
	^ isWasmBool
		  ifTrue: [
			  insns anySatisfy: [ :ln |
				  (ln includesSubstring: '@ioHeartbeatPollCountdown') or: [
					  ln includesSubstring: '@llvmir_rt_aot_events(' ] ] ]
		  ifFalse: [
			  insns anySatisfy: [ :ln |
				  (ln includesSubstring: 'load volatile ptr') or: [
					  ln includesSubstring: '@llvmir_rt_aot_events(' ] ] ]
]

{ #category : 'helpers - IR parser & verifier' }
LLVMAOTOfflineParityTest >> lineHasWordToken: wordString in: lineString [

	| idx wLen lLen |
	wLen := wordString size.
	lLen := lineString size.
	idx := 1.
	[
		idx := lineString findString: wordString startingAt: idx.
		idx > 0 ] whileTrue: [
		| beforeOk afterOk |
		beforeOk := idx = 1 or: [
			            | prev |
			            prev := lineString at: idx - 1.
			            (prev isAlphaNumeric or: [ prev = $_ ]) not ].
		afterOk := idx + wLen > lLen or: [
			           | nxt |
			           nxt := lineString at: idx + wLen.
			           (nxt isAlphaNumeric or: [ nxt = $_ ]) not ].
		(beforeOk and: [ afterOk ]) ifTrue: [ ^ true ].
		idx := idx + 1 ].
	^ false
]

{ #category : 'helpers - IR parser & verifier' }
LLVMAOTOfflineParityTest >> parseAotTableEntriesFrom: irText [
	"Answer Array of `{ methodIdString. flagsInt. pinInt }` parsed from `@llvmir_aot_table`."

	| lines inTable entries |
	lines := irText lines.
	inTable := false.
	entries := OrderedCollection new.
	lines do: [ :ln |
		| s |
		s := ln trimBoth.
		inTable
			ifFalse: [
				((s beginsWith: '@llvmir_aot_table = ') and: [ s endsWith: '[' ]) ifTrue: [
					inTable := true ] ]
			ifTrue: [
				(s beginsWith: '], align')
					ifTrue: [ inTable := false ]
					ifFalse: [
						(s beginsWith: '%struct.LLVMIRAotEntry') ifTrue: [
							entries add: (self parseSingleAotTableEntryLine: s) ] ] ] ].
	^ entries asArray
]

{ #category : 'helpers - IR parser & verifier' }
LLVMAOTOfflineParityTest >> parsePass3ModuleIR: irText [

	| funcs mdMap curFn curBlk inSwitch switchLines |
	funcs := Dictionary new.
	mdMap := Dictionary new.
	curFn := nil.
	curBlk := nil.
	inSwitch := false.
	switchLines := nil.

	irText lines do: [ :ln |
		| trimmed |
		trimmed := ln trimBoth.
		curFn isNil
			ifTrue: [
				((trimmed beginsWith: 'define ') and: [ trimmed endsWith: '{' ])
					ifTrue: [
						| atPos openPos fnName |
						atPos := trimmed indexOf: $@.
						openPos := trimmed indexOf: $( startingAt: atPos + 1.
						fnName := trimmed copyFrom: atPos + 1 to: openPos - 1.
						(fnName first = $" and: [ fnName last = $" ]) ifTrue: [
							fnName := fnName copyFrom: 2 to: fnName size - 1 ].
						curFn := Dictionary new
							         at: #name put: fnName;
							         at: #header put: trimmed;
							         at: #blockOrder put: OrderedCollection new;
							         at: #blocks put: Dictionary new;
							         yourself.
						curBlk := nil ]
					ifFalse: [
						(trimmed beginsWith: '!') ifTrue: [
							| eqPos lhs |
							eqPos := trimmed indexOf: $=.
							eqPos > 2 ifTrue: [
								lhs := (trimmed copyFrom: 2 to: eqPos - 1) trimBoth.
								(lhs isNotEmpty and: [ lhs allSatisfy: [ :c | c isDigit ] ]) ifTrue: [
									| idNum |
									idNum := lhs asInteger.
									self
										deny: (mdMap includesKey: idNum)
										description: 'Duplicate metadata definition !' , idNum asString.
									mdMap at: idNum put: (trimmed copyFrom: eqPos + 1 to: trimmed size) trimBoth ] ] ] ] ]
			ifFalse: [
				trimmed = '}'
					ifTrue: [
						funcs at: (curFn at: #name) put: curFn.
						curFn := nil.
						curBlk := nil ]
					ifFalse: [
						(trimmed isEmpty or: [ trimmed beginsWith: ';' ]) ifFalse: [
							inSwitch
								ifTrue: [
									switchLines nextPut: Character space; nextPutAll: trimmed.
									((trimmed beginsWith: ']') or: [ trimmed = ']' ]) ifTrue: [
										((curFn at: #blocks) at: curBlk) add: switchLines contents.
										inSwitch := false.
										switchLines := nil ] ]
								ifFalse: [
									((ln beginsWith: ' ') not and: [ trimmed endsWith: ':' ])
										ifTrue: [
											curBlk := trimmed allButLast.
											(curBlk first = $" and: [ curBlk last = $" ]) ifTrue: [
												curBlk := curBlk copyFrom: 2 to: curBlk size - 1 ].
											self
												deny: ((curFn at: #blocks) includesKey: curBlk)
												description: 'Duplicate block label ' , curBlk , ' in @' , (curFn at: #name).
											(curFn at: #blockOrder) add: curBlk.
											(curFn at: #blocks) at: curBlk put: OrderedCollection new ]
										ifFalse: [
											((trimmed beginsWith: 'switch ') and: [ trimmed endsWith: '[' ])
												ifTrue: [
													inSwitch := true.
													switchLines := WriteStream on: (String new: 128).
													switchLines nextPutAll: trimmed ]
												ifFalse: [ ((curFn at: #blocks) at: curBlk) add: trimmed ] ] ] ] ] ] ].

	funcs valuesDo: [ :f |
		| bDict |
		bDict := f at: #blocks.
		bDict keys do: [ :k | bDict at: k put: (bDict at: k) asArray ].
		f at: #blockOrder put: (f at: #blockOrder) asArray ].

	^ Dictionary new
		  at: #functions put: funcs;
		  at: #metadata put: mdMap;
		  yourself
]

{ #category : 'helpers - IR parser & verifier' }
LLVMAOTOfflineParityTest >> parseSingleAotTableEntryLine: lineString [
	"Parse `%struct.LLVMIRAotEntry { i64 H, i64 HD, i32 LEN, i32 FLAGS, ptr @llvmir_aot_bc_ID, ... }[,] ; pin=P`."

	| bcTag bcIdx commaAfterId mid beforeBc i32SecondIdx flagsStr pinIdx pinVal |
	bcTag := 'ptr @llvmir_aot_bc_'.
	bcIdx := lineString findString: bcTag.
	self assert: bcIdx > 0 description: 'Malformed AOT table line: ' , lineString.
	commaAfterId := lineString indexOf: $, startingAt: bcIdx + bcTag size.
	mid := (lineString copyFrom: bcIdx + bcTag size to: commaAfterId - 1) trimBoth.

	beforeBc := lineString copyFrom: 1 to: bcIdx - 1.
	i32SecondIdx := beforeBc findString: ', i32 ' startingAt: (beforeBc findString: ', i32 ') + 6.
	self assert: i32SecondIdx > 0.
	flagsStr := (beforeBc
		             copyFrom: i32SecondIdx + 6
		             to: (beforeBc indexOf: $, startingAt: i32SecondIdx + 6) - 1) trimBoth.

	pinIdx := lineString findString: '; pin='.
	self assert: pinIdx > 0.
	pinVal := (lineString copyFrom: pinIdx + 6 to: pinIdx + 6) asInteger.
	^ {
		  mid.
		  flagsStr asInteger.
		  pinVal }
]

{ #category : 'tests - M4 schema & lowering' }
LLVMAOTOfflineParityTest >> testM4CapAtFourSpecializations [

	| sortedTypes specsIn entry spec |
	sortedTypes := LLVMAOTMethodSpec allowedSpecTypes sorted.
	self assert: sortedTypes size equals: 8.
	specsIn := sortedTypes collect: [ :t |
		           Dictionary new
			           at: 'types' put: (Dictionary new at: '0' put: t; yourself);
			           at: 'sources' put: { 's_' , t };
			           yourself ].
	entry := self
		         makeEntryNamed: 'MyBench>>#sum:'
		         id: 'm000_cap'
		         bytecodes: self byteSumBc
		         numArgs: 1
		         numTemps: 3
		         numLiterals: 2
		         extra: (Dictionary new at: 'specializations' put: specsIn asArray; yourself).
	spec := LLVMAOTMethodSpec fromProfileRecord: entry.
	self assert: spec specializations size equals: LLVMAOTMethodSpec maxSpecializations.
	self assert: spec specializations size equals: 4.
	1 to: 4 do: [ :i |
		self
			assert: ((spec specializations at: i) at: 'types')
			equals: ((specsIn at: i) at: 'types') ]
]

{ #category : 'tests - M4 schema & lowering' }
LLVMAOTOfflineParityTest >> testM4CoreProfileValidationAndCompilation [

	| synthProfile ir repoRoot coreRef |
	synthProfile := Dictionary new
		                at: 'format_version' put: 1;
		                at: 'methods' put: {
				                (self
					                 makeEntryNamed: 'Integer>>#benchSum:'
					                 id: 'm000_Integer_benchSum'
					                 bytecodes: self smiSumBc
					                 numArgs: 1
					                 numTemps: 3
					                 numLiterals: 2
					                 extra: nil).
				                (self
					                 makeEntryNamed: 'Float>>#calc:and:'
					                 id: 'm001_Float_calc'
					                 bytecodes: self floatArithBc
					                 numArgs: 2
					                 numTemps: 2
					                 numLiterals: 2
					                 extra: nil) };
		                yourself.
	(synthProfile at: 'methods') do: [ :it |
		| mSpec dec |
		mSpec := LLVMAOTMethodSpec fromProfileRecord: it.
		self assert: mSpec unroll isNil.
		self deny: mSpec vectorize.
		self assert: mSpec specializations isEmpty.
		dec := LLVMSistaDecoder decodeBytecodes: mSpec bytecodes.
		self assert: dec reachableInstructions isNotEmpty ].
	ir := LLVMAOTProfileCompiler
		      compileProfileDictionary: synthProfile
		      targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT.
	self
		assertValidPass3ModuleIR: ir
		target: #x86_64
		withJit: true
		address32: false
		debugInfo: false.

	repoRoot := self pharoVmRepoRootOrNil.
	repoRoot ifNil: [ self skip: 'No pharo-vm checkout' ].
	coreRef := repoRoot / 'src' / 'llvmir' / 'profiles' / 'aot_core_profile.json'.
	self assert: coreRef exists.

	[
		| prof methods coreIr |
		prof := LLVMAOTProfileAuditor parseJSONString:
			        (coreRef readStreamEncoded: 'utf8' do: [ :rs | rs contents ]).
		methods := prof at: 'methods'.
		self assert: methods size > 100.
		methods do: [ :it |
			| mSpec hd bc |
			mSpec := LLVMAOTMethodSpec fromProfileRecord: it.
			hd := mSpec headerOop.
			bc := mSpec bytecodes.
			self assert: (hd bitAnd: 7) equals: 1.
			self assert: (hd bitShift: -63) equals: 1.
			self assert: (hd bitAnd: 16r80000) equals: 0.
			self assert: (it at: 'num_args') equals: ((hd bitShift: -27) bitAnd: 16rF).
			self assert: (it at: 'num_temps') equals: ((hd bitShift: -21) bitAnd: 16r3F).
			self assert: (it at: 'num_literals') equals: ((hd bitShift: -3) bitAnd: 16r7FFF).
			self assert: (it at: 'bc_start') equals: (hd bitAnd: 16r3FFF8) + 16.
			self assert: (it at: 'bc_len') equals: bc size.
			self assert: bc size <= LLVMAOTMethodSpec maxBytecodeLength.
			self assert: mSpec unroll isNil.
			self deny: mSpec vectorize.
			self assert: mSpec specializations isEmpty.
			self deny: (it includesKey: 'specializations').
			self deny: (it includesKey: 'aot_unroll').
			self deny: (it includesKey: 'aot_vectorize').
			LLVMSistaDecoder decodeBytecodes: bc ].
		coreIr := LLVMAOTProfileCompiler
			          compileProfileDictionary: prof
			          targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT.
		self
			assertValidPass3ModuleIR: coreIr
			target: #x86_64
			withJit: true
			address32: false
			debugInfo: false ] value
]

{ #category : 'tests - M4 schema & lowering' }
LLVMAOTOfflineParityTest >> testM4DebugInfoDwarfMetadataAndCanonicalAdoption [

	| prof opts ir tmpCanon matchingIr mismatchIr |
	prof := self buildM4ProfileDictionary.
	opts := Dictionary new
		        at: #debugInfo put: true;
		        at: #profilePath put: '/tmp/aot-parity/m4_debug_profile.json';
		        yourself.
	ir := LLVMAOTProfileCompiler
		      compileProfileDictionary: prof
		      targetLayout: (LLVMTargetLayout forArch: #aarch64 os: #darwin withJIT: true address32: false)
		      options: opts.
	self
		assertValidPass3ModuleIR: ir
		target: #aarch64
		withJit: true
		address32: false
		debugInfo: true.
	self assert: (ir includesSubstring: '!DIFile(filename: "m4_debug_profile.json", directory: ".")').
	self deny: (ir includesSubstring: '/tmp/aot-parity').
	self assert: (ir includesSubstring: 'producer: "Pharo LLVM-IR Pass 3 AOT"').
	self assert: (ir includesSubstring: 'name: "Bench>>#byteSum:", linkageName: "llvmir_aot_fn_m000_Bench_byteSum"').

	"--debug-info is native-only and MUST signal Error on wasm64"
	self assertSchemaError: [
		LLVMAOTProfileCompiler
			compileProfileDictionary: prof
			targetLayout: (LLVMTargetLayout forArch: #wasm64 os: #emscripten withJIT: false address32: true)
			options: opts ].

	"Canonical datalayout/triple adoption adopts matching arch+os and ignores mismatched arch"
	tmpCanon := FileLocator temp / ('m9c_canon_' , UUID new asString , '.ll').
	[
		tmpCanon writeStreamDo: [ :ws |
			ws
				nextPutAll: 'target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"';
				lf;
				nextPutAll: 'target triple = "x86_64-pc-linux-gnu"';
				lf;
				nextPutAll: 'define i64 @bc_nop() { ret i64 0 }';
				lf ].
		matchingIr := LLVMAOTProfileCompiler
			              compileProfileDictionary: (Dictionary new
					               at: 'format_version' put: 1;
					               at: 'methods' put: #(  );
					               yourself)
			              targetLayout: (LLVMTargetLayout forArch: #x86_64 os: #linux withJIT: true address32: false)
			              options: (Dictionary new at: #canonicalPath put: tmpCanon fullName; yourself).
		self assert: (matchingIr includesSubstring: 'target triple = "x86_64-pc-linux-gnu"').

		mismatchIr := LLVMAOTProfileCompiler
			              compileProfileDictionary: (Dictionary new
					               at: 'format_version' put: 1;
					               at: 'methods' put: #(  );
					               yourself)
			              targetLayout: (LLVMTargetLayout forArch: #aarch64 os: #linux withJIT: true address32: false)
			              options: (Dictionary new at: #canonicalPath put: tmpCanon fullName; yourself).
		self assert: (mismatchIr includesSubstring: 'target triple = "aarch64-unknown-linux-gnu"') ]
		ensure: [ tmpCanon ensureDelete ]
]

{ #category : 'tests - M4 schema & lowering' }
LLVMAOTOfflineParityTest >> testM4IRGoldenAllTargetsLatchMetadataAndAliasGuards [

	| prof configs |
	prof := self buildM4ProfileDictionary.
	configs := {
		           #( #x86_64 #linux false true false ).
		           #( #x86_64 #linux false false false ).
		           #( #x86_64 #linux false true true ).
		           #( #aarch64 #linux false true false ).
		           #( #aarch64 #darwin false false false ).
		           #( #wasm64 #emscripten false false false ).
		           #( #wasm64 #emscripten true false false ).
		           #( #wasm64 #emscripten false true false ) }.

	configs do: [ :cfg |
		| arch os addr32 withJit dbg layout opts ir parsed funcs useJitOffs expArrOff expBarrOff fnBs bsBlocks bsText latch1 latch2 fnNest innerLatches outerLatches fnC1s fnC1t |
		arch := cfg first.
		os := cfg second.
		addr32 := cfg third.
		withJit := cfg fourth.
		dbg := cfg fifth.
		layout := LLVMTargetLayout
			          forArch: arch
			          os: os
			          withJIT: withJit
			          address32: addr32.
		opts := Dictionary new
			        at: #debugInfo put: dbg;
			        at: #profilePath put: '/tmp/m4b_test_profile.json';
			        yourself.
		ir := LLVMAOTProfileCompiler
			      compileProfileDictionary: prof
			      targetLayout: layout
			      options: opts.
		parsed := self
			          assertValidPass3ModuleIR: ir
			          target: arch
			          withJit: withJit
			          address32: addr32
			          debugInfo: dbg.
		(arch == #x86_64 and: [ withJit and: [ dbg not ] ]) ifTrue: [
			self dumpTestIR: ir named: 'm4_spec_x86_64.ll' ].
		(arch == #x86_64 and: [ withJit and: [ dbg ] ]) ifTrue: [
			self assert: (ir includesSubstring: '!DIFile(filename: "m4b_test_profile.json", directory: ".")').
			self deny: (ir includesSubstring: '/tmp/m4b_test_profile.json').
			self dumpTestIR: ir named: 'm4_debug_info_x86_64.ll' ].
		(arch == #aarch64 and: [ os == #linux and: [ withJit ] ]) ifTrue: [
			self dumpTestIR: ir named: 'm4_spec_aarch64.ll' ].
		(arch == #wasm64 and: [ addr32 ]) ifTrue: [
			self dumpTestIR: ir named: 'm4_spec_wasm64_a32.ll' ].
		funcs := parsed at: #functions.

		"HotState classIndex offsets & entry/OSR specialization guard blocks"
		useJitOffs := withJit and: [ arch ~~ #wasm64 ].
		expArrOff := useJitOffs ifTrue: [ 440 ] ifFalse: [ 320 ].
		expBarrOff := useJitOffs ifTrue: [ 444 ] ifFalse: [ 324 ].
		fnBs := funcs at: 'llvmir_aot_fn_m000_Bench_byteSum'.
		bsBlocks := fnBs at: #blocks.
		bsText := String streamContents: [ :s |
			          (fnBs at: #blockOrder) do: [ :b |
				          (bsBlocks at: b) do: [ :ins | s nextPutAll: ins; lf ] ] ].
		self assert: (bsText includesSubstring: 'getelementptr inbounds i8, ptr %vm, i64 ' , expArrOff asString).
		self assert: (bsText includesSubstring: 'getelementptr inbounds i8, ptr %vm, i64 ' , expBarrOff asString).
		#( 'spec_chk_1' 'spec_chk_2' 'osr_spec_chk_4_1' 'osr_spec_chk_4_2' 'v1_pc_0_entry' 'v2_pc_0_entry' ) do: [ :lbl |
			self assert: (bsBlocks includesKey: lbl) ].

		"Both latches of v1_pc_4_scalar and v2_pc_4_entry MUST share the exact same !llvm.loop ID"
		latch1 := self extractLoopMetadataIdsTargeting: 'v1_pc_4_scalar' inFunction: fnBs.
		self assert: latch1 size equals: 2.
		self assert: latch1 first equals: latch1 second.
		latch2 := self extractLoopMetadataIdsTargeting: 'v2_pc_4_entry' inFunction: fnBs.
		self assert: latch2 size equals: 2.
		self assert: latch2 first equals: latch2 second.

		"Nested loop attaches !llvm.loop ONLY to inner header (pc_11_entry), NOT outer (pc_4_entry)"
		fnNest := funcs at: 'llvmir_aot_fn_m002_Bench_nested'.
		innerLatches := self extractLoopMetadataIdsTargeting: 'pc_11_entry' inFunction: fnNest.
		outerLatches := self extractLoopMetadataIdsTargeting: 'pc_4_entry' inFunction: fnNest.
		self assert: innerLatches size equals: 2.
		self assert: outerLatches isEmpty.
		self assert: (ir includesSubstring: '!{!"llvm.loop.unroll.count", i32 1}').
		self assert: (ir includesSubstring: '!{!"llvm.loop.unroll.count", i32 4}').
		self assert: (ir includesSubstring: '!{!"llvm.loop.vectorize.enable"}').

		"C1 stack-alias & temp-alias post-safepoint / OSR re-guards"
		fnC1s := funcs at: 'llvmir_aot_fn_m005_Bench_c1StackAlias'.
		self
			assertGuardChainFrom: 'v1_rechk_3'
			toPass: 'v1_pc_3_entry'
			andFail: 'pc_3_entry'
			inFunction: fnC1s
			loadsAll: #( 'load i64, ptr %tmp.0' 'load i64, ptr %stk.0' )
			description: 'c1StackAlias post-send reload guard'.

		fnC1t := funcs at: 'llvmir_aot_fn_m006_Bench_c1TempAliasLoop'.
		self
			assertGuardChainFrom: 'osr_spec_chk_6_1'
			toPass: 'v1_pc_6_entry'
			andFail: 'pc_6_entry'
			inFunction: fnC1t
			loadsAll: #( 'load i64, ptr %tmp.0' 'load i64, ptr %tmp.1' )
			description: 'c1TempAliasLoop OSR guard'.
		self
			assertGuardChainFrom: 'v1_rechk_14'
			toPass: 'v1_pc_14_entry'
			andFail: 'pc_14_entry'
			inFunction: fnC1t
			loadsAll: #( 'load i64, ptr %tmp.0' 'load i64, ptr %tmp.1' )
			description: 'c1TempAliasLoop post-send reload guard' ]
]

{ #category : 'tests - M4 schema & lowering' }
LLVMAOTOfflineParityTest >> testM4PushNewArrayPopIntoArrayStackDepth [

	| pairBc prof ir parsed fn naBlk pc4Blk |
	pairBc := #[ 64 65 231 130 92 ].
	prof := Dictionary new
		        at: 'format_version' put: 1;
		        at: 'methods' put: {
				        (self
					         makeEntryNamed: 'ArrayPairBench>>#pair:with:'
					         id: 'm000_ArrayPairBench_pair_with'
					         bytecodes: pairBc
					         numArgs: 2
					         numTemps: 2
					         numLiterals: 2
					         extra: nil) };
		        yourself.
	ir := LLVMAOTProfileCompiler
		      compileProfileDictionary: prof
		      targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT.
	parsed := self
		          assertValidPass3ModuleIR: ir
		          target: #x86_64
		          withJit: true
		          address32: false
		          debugInfo: false.
	fn := (parsed at: #functions) at: 'llvmir_aot_fn_m000_ArrayPairBench_pair_with'.
	naBlk := (fn at: #blocks) at: 'na_alloc'.
	self
		assert: (naBlk anySatisfy: [ :ins | (ins beginsWith: 'store i64 ') and: [ ins includesSubstring: ', ptr %stk.0' ] ])
		description: 'Expected op 231 popIntoArray=130 to store new Array into %stk.0'.
	self deny: (naBlk anySatisfy: [ :ins | ins includesSubstring: ', ptr %stk.2' ]).
	pc4Blk := (fn at: #blocks) at: 'pc_4_entry'.
	self assert: (pc4Blk anySatisfy: [ :ins | ins includesSubstring: 'load i64, ptr %stk.0' ])
]

{ #category : 'tests - M4 schema & lowering' }
LLVMAOTOfflineParityTest >> testM4RejectsInvalidSchemaAndDuplicateIds [

	| specOf badExtras e1 e2 |
	specOf := [ :typesPairs :extraPairs |
	          | td sp |
	          td := Dictionary new.
	          typesPairs do: [ :a | td at: a key put: a value ].
	          sp := Dictionary new at: 'types' put: td; yourself.
	          extraPairs do: [ :a | sp at: a key put: a value ].
	          Dictionary new at: 'specializations' put: { sp }; yourself ].

	badExtras := {
		             (specOf value: { '0' -> 'Float' } value: #(  )).
		             (specOf value: { '0' -> 'Object' } value: #(  )).
		             (specOf value: { '0' -> 'String' } value: #(  )).
		             (specOf value: { '0' -> 123 } value: #(  )).
		             (specOf value: { '0' -> #SmallInteger } value: #(  )).
		             (specOf value: #(  ) value: #(  )).
		             (specOf value: { '1' -> 'SmallInteger' } value: #(  )).
		             (specOf value: { '-1' -> 'SmallInteger' } value: #(  )).
		             (specOf value: { '00' -> 'SmallInteger' } value: #(  )).
		             (specOf value: { 'x' -> 'SmallInteger' } value: #(  )).
		             (specOf value: { (Character value: 16r00B2) asString -> 'SmallInteger' } value: #(  )).
		             (specOf value: { (Character value: 16r0661) asString -> 'SmallInteger' } value: #(  )).
		             (Dictionary new at: 'aot_unroll' put: 0; yourself).
		             (Dictionary new at: 'aot_unroll' put: -1; yourself).
		             (Dictionary new at: 'aot_unroll' put: 33; yourself).
		             (Dictionary new at: 'aot_unroll' put: true; yourself).
		             (Dictionary new at: 'aot_unroll' put: false; yourself).
		             (Dictionary new at: 'aot_unroll' put: '4'; yourself).
		             (Dictionary new at: 'aot_unroll' put: nil; yourself).
		             (specOf value: { '0' -> 'ByteArray' } value: { 'unroll' -> 0 }).
		             (specOf value: { '0' -> 'ByteArray' } value: { 'unroll' -> 33 }).
		             (specOf value: { '0' -> 'ByteArray' } value: { 'unroll' -> true }).
		             (Dictionary new at: 'aot_vectorize' put: 1; yourself).
		             (Dictionary new at: 'aot_vectorize' put: 'true'; yourself).
		             (Dictionary new at: 'aot_vectorize' put: 'false'; yourself).
		             (Dictionary new at: 'aot_vectorize' put: nil; yourself).
		             (specOf value: { '0' -> 'ByteArray' } value: { 'vectorize' -> 1 }).
		             (specOf value: { '0' -> 'ByteArray' } value: { 'extra_bogus' -> 1 }).
		             (Dictionary new at: 'aot_target' put: nil; yourself).
		             (Dictionary new at: 'aot_target' put: 123; yourself).
		             (Dictionary new at: 'aot_target' put: 'bogus'; yourself).
		             (Dictionary new at: 'specializations' put: nil; yourself).
		             (Dictionary new at: 'specializations' put: 'not-a-list'; yourself).
		             (Dictionary new at: 'bc_len' put: 999; yourself).
		             (Dictionary new at: 'num_args' put: 7; yourself).
		             (Dictionary new at: 'fnv1a_64' put: '0x0000000000000000'; yourself).
		             (Dictionary new at: 'header_oop' put: '0x0000000008600011'; yourself).
		             (Dictionary new at: 'header_oop' put: '0x8000000008680011'; yourself) }.

	badExtras withIndexDo: [ :extra :idx |
		| entry |
		entry := self
			         makeEntryNamed: 'MyBench>>#sum:'
			         id: 'm_bad_' , idx asString
			         bytecodes: self byteSumBc
			         numArgs: 1
			         numTemps: 3
			         numLiterals: 2
			         extra: extra.
		self assertSchemaError: [ LLVMAOTMethodSpec fromProfileRecord: entry ].
		self assertSchemaError: [
			LLVMAOTProfileCompiler
				compileProfileDictionary: (Dictionary new
						 at: 'format_version' put: 1;
						 at: 'methods' put: { entry };
						 yourself)
				targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT ] ].

	#( 'id' 'name' 'fnv1a_64' 'header_oop' 'bytecodes' ) do: [ :reqKey |
		| entry |
		entry := self
			         makeEntryNamed: 'MyBench>>#sum:'
			         id: 'm000_req'
			         bytecodes: self byteSumBc
			         numArgs: 1
			         numTemps: 3
			         numLiterals: 2
			         extra: nil.
		entry removeKey: reqKey.
		self assertSchemaError: [ LLVMAOTMethodSpec fromProfileRecord: entry ] ].

	{ ''. 'bad-id'. 'has space'. 'a.b'. 123. nil } do: [ :badId |
		| entry |
		entry := self
			         makeEntryNamed: 'MyBench>>#sum:'
			         id: 'm000_ok'
			         bytecodes: self byteSumBc
			         numArgs: 1
			         numTemps: 3
			         numLiterals: 2
			         extra: nil.
		entry at: 'id' put: badId.
		self assertSchemaError: [ LLVMAOTMethodSpec fromProfileRecord: entry ] ].

	{ ''. '   '. 123. nil } do: [ :badName |
		| entry |
		entry := self
			         makeEntryNamed: 'MyBench>>#sum:'
			         id: 'm000_ok'
			         bytecodes: self byteSumBc
			         numArgs: 1
			         numTemps: 3
			         numLiterals: 2
			         extra: nil.
		entry at: 'name' put: badName.
		self assertSchemaError: [ LLVMAOTMethodSpec fromProfileRecord: entry ] ].

	"Duplicate method id across profile entries MUST raise Error"
	e1 := self
		      makeEntryNamed: 'MyBench>>#sum1:'
		      id: 'm000_dup'
		      bytecodes: self byteSumBc
		      numArgs: 1
		      numTemps: 3
		      numLiterals: 2
		      extra: nil.
	e2 := self
		      makeEntryNamed: 'MyBench>>#sum2:'
		      id: 'm000_dup'
		      bytecodes: self smiSumBc
		      numArgs: 1
		      numTemps: 3
		      numLiterals: 2
		      extra: nil.
	self assertSchemaError: [
		LLVMAOTProfileCompiler
			compileProfileDictionary: (Dictionary new
					 at: 'format_version' put: 1;
					 at: 'methods' put: { e1. e2 };
					 yourself)
			targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT ]
]

{ #category : 'tests - M4 schema & lowering' }
LLVMAOTOfflineParityTest >> testM4ValidSpecializationsAndLoopHints [

	| eFalse specFalse |
	LLVMAOTMethodSpec allowedSpecTypes do: [ :t |
		| entry spec |
		entry := self
			         makeEntryNamed: 'MyBench>>#sum:'
			         id: 'm000_valid'
			         bytecodes: self byteSumBc
			         numArgs: 1
			         numTemps: 3
			         numLiterals: 2
			         extra: (Dictionary new
					          at: 'specializations'
					          put: { (Dictionary new
							           at: 'types' put: (Dictionary new
									            at: 'self' put: t;
									            at: '0' put: t;
									            yourself);
							           at: 'unroll' put: 4;
							           at: 'vectorize' put: true;
							           at: 'sources' put: #( 'p15' );
							           yourself) };
					          yourself).
		spec := LLVMAOTMethodSpec fromProfileRecord: entry.
		self assert: spec unroll isNil.
		self deny: spec vectorize.
		self assert: spec specializations size equals: 1.
		self
			assert: (spec specializations first at: 'types')
			equals: (Dictionary new at: 'self' put: t; at: '0' put: t; yourself).
		self assert: (spec specializations first at: 'unroll') equals: 4.
		self assert: (spec specializations first at: 'vectorize') ].

	#( 1 2 16 32 ) do: [ :u |
		| entry spec |
		entry := self
			         makeEntryNamed: 'MyBench>>#sum:'
			         id: 'm000_u'
			         bytecodes: self byteSumBc
			         numArgs: 1
			         numTemps: 3
			         numLiterals: 2
			         extra: (Dictionary new
					          at: 'aot_unroll' put: u;
					          at: 'aot_vectorize' put: true;
					          at: 'aot_target' put: 'native';
					          yourself).
		spec := LLVMAOTMethodSpec fromProfileRecord: entry.
		self assert: spec unroll equals: u.
		self assert: spec vectorize.
		self assert: spec aotTarget equals: 'native'.
		self assert: spec specializations isEmpty ].

	eFalse := self
		          makeEntryNamed: 'MyBench>>#sum:'
		          id: 'm000_false'
		          bytecodes: self byteSumBc
		          numArgs: 1
		          numTemps: 3
		          numLiterals: 2
		          extra: (Dictionary new
				           at: 'aot_vectorize' put: false;
				           at: 'aot_target' put: 'all';
				           yourself).
	specFalse := LLVMAOTMethodSpec fromProfileRecord: eFalse.
	self assert: specFalse unroll isNil.
	self deny: specFalse vectorize.
	self assert: specFalse aotTarget equals: 'all'.
	self assert: specFalse specializations isEmpty
]

{ #category : 'tests - M4 schema & lowering' }
LLVMAOTOfflineParityTest >> testM6ExtSendWithExtBDecodeAndValidation [

	| dec8 dec10 dec10a |
	"Negative extB (-1 = 255 signed) and extB = 32 (> 31) on opcode 234 MUST raise LLVMOrcUnsupportedMethod"
	self
		should: [ LLVMSistaDecoder decodeBytecodes: #[ 76 64 225 255 234 0 92 ] ]
		raise: LLVMOrcUnsupportedMethod.
	self
		should: [ LLVMSistaDecoder decodeBytecodes: #[ 76 64 225 32 234 0 92 ] ]
		raise: LLVMOrcUnsupportedMethod.

	dec8 := LLVMSistaDecoder decodeBytecodes: self extSend8Bc.
	self assert: (dec8 depthAtPc: 9) equals: 9.
	self assert: (dec8 depthAtPc: 13) equals: 1.
	self assert: dec8 maxStackDepth equals: 9.
	self assert: (dec8 byPc at: 9) sendNumArgs equals: 8.

	dec10 := LLVMSistaDecoder decodeBytecodes: self extSend10Bc.
	self assert: (dec10 depthAtPc: 11) equals: 11.
	self assert: (dec10 depthAtPc: 15) equals: 1.
	self assert: dec10 maxStackDepth equals: 11.
	self assert: (dec10 byPc at: 11) sendNumArgs equals: 10.
	self assert: (dec10 byPc at: 11) sendLiteralIndex equals: 1.

	dec10a := LLVMSistaDecoder decodeBytecodes: self extSend10ExtABc.
	self assert: (dec10a depthAtPc: 11) equals: 11.
	self assert: (dec10a depthAtPc: 17) equals: 1.
	self assert: dec10a maxStackDepth equals: 11.
	self assert: (dec10a byPc at: 11) sendNumArgs equals: 10.
	self assert: (dec10a byPc at: 11) sendLiteralIndex equals: 34
]

{ #category : 'tests - M4 schema & lowering' }
LLVMAOTOfflineParityTest >> testM6ExtSendWithExtBIRAndEntry0ZeroDpc [

	| prof configs |
	prof := Dictionary new
		        at: 'format_version' put: 1;
		        at: 'methods' put: {
				        (self makeEntryNamed: 'ExtSendBench>>#send8:' id: 'm000_ExtSendBench_send8' bytecodes: self extSend8Bc numArgs: 8 numTemps: 8 numLiterals: 4 extra: nil).
				        (self makeEntryNamed: 'ExtSendBench>>#send10:' id: 'm001_ExtSendBench_send10' bytecodes: self extSend10Bc numArgs: 10 numTemps: 10 numLiterals: 4 extra: nil).
				        (self makeEntryNamed: 'ExtSendBench>>#send10ExtA:' id: 'm002_ExtSendBench_send10ExtA' bytecodes: self extSend10ExtABc numArgs: 10 numTemps: 10 numLiterals: 40 extra: nil).
				        (self makeEntryNamed: 'ExtSendBench>>#smiSum:' id: 'm003_ExtSendBench_smiSum' bytecodes: self smiSumBc numArgs: 1 numTemps: 3 numLiterals: 2 extra: nil) };
		        yourself.
	configs := {
		           #( #x86_64 #linux false true ).
		           #( #aarch64 #linux false false ).
		           #( #wasm64 #emscripten true false ) }.

	configs do: [ :cfg |
		| arch os addr32 withJit layout ir parsed funcs fn8 ir8 fn10 ir10 fn10a ir10a |
		arch := cfg first.
		os := cfg second.
		addr32 := cfg third.
		withJit := cfg fourth.
		layout := LLVMTargetLayout forArch: arch os: os withJIT: withJit address32: addr32.
		ir := LLVMAOTProfileCompiler compileProfileDictionary: prof targetLayout: layout.
		parsed := self
			          assertValidPass3ModuleIR: ir
			          target: arch
			          withJit: withJit
			          address32: addr32
			          debugInfo: false.
		funcs := parsed at: #functions.

		fn8 := funcs at: 'llvmir_aot_fn_m000_ExtSendBench_send8'.
		ir8 := String streamContents: [ :s |
			       (fn8 at: #blockOrder) do: [ :b | ((fn8 at: #blocks) at: b) do: [ :ln | s nextPutAll: ln; lf ] ] ].
		self assert: (ir8 includesSubstring: ', i32 8, i32 %depth').

		fn10 := funcs at: 'llvmir_aot_fn_m001_ExtSendBench_send10'.
		ir10 := String streamContents: [ :s |
			        (fn10 at: #blockOrder) do: [ :b | ((fn10 at: #blocks) at: b) do: [ :ln | s nextPutAll: ln; lf ] ] ].
		self assert: (ir10 includesSubstring: ', i32 10, i32 %depth').

		fn10a := funcs at: 'llvmir_aot_fn_m002_ExtSendBench_send10ExtA'.
		ir10a := String streamContents: [ :s |
			         (fn10a at: #blockOrder) do: [ :b | ((fn10a at: #blocks) at: b) do: [ :ln | s nextPutAll: ln; lf ] ] ].
		self assert: (ir10a includesSubstring: ', i32 10, i32 %depth').
		"Literal 34 byte offset = 16 + 34 * 8 = 288"
		self assert: (ir10a includesSubstring: 'i64 288').

		withJit ifTrue: [
			| e0Fn e0Ir |
			e0Fn := funcs at: 'llvmir_aot_e0_m000_ExtSendBench_send8'.
			e0Ir := String streamContents: [ :s |
				        (e0Fn at: #blockOrder) do: [ :b | ((e0Fn at: #blocks) at: b) do: [ :ln | s nextPutAll: ln; lf ] ] ].
			self assert:
				(e0Ir includesSubstring:
					 '@llvmir_aot_exec_e0(ptr %vm, ptr @llvmir_aot_fn_m000_ExtSendBench_send8, ptr %sp, ptr %fp, i64 0, i64 %method)') ] ]
]

{ #category : 'tests - M4 schema & lowering' }
LLVMAOTOfflineParityTest >> testM9bExtAFullClosureOver256LiteralsAndBailoutIp [

	| dec insCl dec2 insCl2 entry1 entry2 bcStart1 bcStart2 prof configs |
	dec := LLVMSistaDecoder decodeBytecodes: self extAFullClosureBc.
	self assert: (dec instructions collect: #pc) asArray equals: #( 0 1 6 7 ).
	insCl := dec byPc at: 1.
	self assert: insCl opcode equals: 249.
	self assert: insCl hasExtA.
	self assert: insCl extA equals: 1.
	self assert: insCl byteLength equals: 5.
	self assert: insCl nextPc equals: 6.
	self assert: insCl literalIndex equals: 258.
	self assert: (dec depthAtPc: 1) equals: 1.
	self assert: (dec depthAtPc: 6) equals: 1.
	self assert: dec maxStackDepth equals: 1.

	dec2 := LLVMSistaDecoder decodeBytecodes: self extAFullClosureAtPc2Bc.
	self assert: (dec2 instructions collect: #pc) asArray equals: #( 0 1 2 7 8 ).
	insCl2 := dec2 byPc at: 2.
	self assert: insCl2 opcode equals: 249.
	self assert: insCl2 hasExtA.
	self assert: insCl2 extA equals: 1.
	self assert: insCl2 byteLength equals: 5.
	self assert: insCl2 nextPc equals: 7.
	self assert: insCl2 literalIndex equals: 258.

	entry1 := self
		          makeEntryNamed: 'ExtAClosureBench>>#makeAndRun:'
		          id: 'm000_ExtAClosureBench_makeAndRun'
		          bytecodes: self extAFullClosureBc
		          numArgs: 1
		          numTemps: 1
		          numLiterals: 265
		          extra: nil.
	entry2 := self
		          makeEntryNamed: 'ExtAClosureBench>>#makeAndRunPc2:'
		          id: 'm001_ExtAClosureBench_makeAndRunPc2'
		          bytecodes: self extAFullClosureAtPc2Bc
		          numArgs: 1
		          numTemps: 1
		          numLiterals: 265
		          extra: nil.
	bcStart1 := entry1 at: 'bc_start'.
	bcStart2 := entry2 at: 'bc_start'.
	prof := Dictionary new
		        at: 'format_version' put: 1;
		        at: 'methods' put: {
				        entry1.
				        entry2.
				        (self makeEntryNamed: 'ExtAClosureBench>>#smiSum:' id: 'm002_ExtAClosureBench_smiSum' bytecodes: self smiSumBc numArgs: 1 numTemps: 3 numLiterals: 2 extra: nil) };
		        yourself.
	configs := {
		           #( #x86_64 #linux false true ).
		           #( #aarch64 #linux false false ).
		           #( #wasm64 #emscripten true false ) }.

	configs do: [ :cfg |
		| layout ir parsed |
		layout := LLVMTargetLayout
			          forArch: cfg first
			          os: cfg second
			          withJIT: cfg fourth
			          address32: cfg third.
		ir := LLVMAOTProfileCompiler compileProfileDictionary: prof targetLayout: layout.
		parsed := self
			          assertValidPass3ModuleIR: ir
			          target: cfg first
			          withJit: cfg fourth
			          address32: cfg third
			          debugInfo: false.
		{
			{ 'llvmir_aot_fn_m000_ExtAClosureBench_makeAndRun'. 1. 6. bcStart1 }.
			{ 'llvmir_aot_fn_m001_ExtAClosureBench_makeAndRunPc2'. 2. 7. bcStart2 } } do: [ :caseSpec |
			| fn startPc nextPc bcStart blocks succs fnText bailLbl unprefixedBailLbl closureGuardBlocks bailBlocks |
			fn := (parsed at: #functions) at: caseSpec first.
			startPc := caseSpec second.
			nextPc := caseSpec third.
			bcStart := caseSpec fourth.
			blocks := fn at: #blocks.
			succs := self buildCFGForFunction: fn.
			fnText := String streamContents: [ :s |
				          (fn at: #blockOrder) do: [ :b | (blocks at: b) do: [ :ln | s nextPutAll: ln; lf ] ] ].

			"Exact literal 258 byte offset = 16 + 258 * 8 = 2080, and continuation branches to %pc_<nextPc>_entry"
			self assert: (fnText includesSubstring: ', i64 2080').
			self assert: (fnText includesSubstring: 'br label %pc_' , nextPc asString , '_entry').

			"ALL 4 closure failure edges (literal ptr tag, literal non-fwd, unmarried context, Eden headroom) MUST target %bail_pc_<startPc> at bcStart + startPc, NEVER bcStart + startPc + 2!"
			bailLbl := 'bail_pc_' , startPc asString.
			unprefixedBailLbl := 'bail_pc_' , (startPc + 2) asString.
			self assert: (blocks includesKey: bailLbl).
			self deny: (blocks includesKey: unprefixedBailLbl).
			closureGuardBlocks := {
				                      ('pc_' , startPc asString , '_entry').
				                      'fc_cb_hdr'.
				                      'fc_cb_ok'.
				                      'fc_ctx' }.
			closureGuardBlocks do: [ :gBlk |
				self
					assert: ((succs at: gBlk) includes: bailLbl)
					description: gBlk , ' must bail out to %' , bailLbl ].
			bailBlocks := (fn at: #blockOrder) select: [ :b | b beginsWith: 'bail_pc_' ].
			self assert: bailBlocks asArray equals: {
					bailLbl.
					('bail_pc_' , nextPc asString) }.
			{ bailLbl } do: [ :bLbl |
				| bailBlkText |
				bailBlkText := String streamContents: [ :s |
					               (blocks at: bLbl) do: [ :ln | s nextPutAll: ln; lf ] ].
				self assert: (bailBlkText includesSubstring: ', i64 ' , (bcStart + startPc) asString).
				self deny: (bailBlkText includesSubstring: ', i64 ' , (bcStart + startPc + 2) asString).
				self assert: (bailBlkText includesSubstring: 'ptr %vm, i64 ' , layout offOutIp asString).
				self assert: (bailBlkText includesSubstring: 'ret i64 ' , layout aotBailoutSentinel asString) ] ] ]
]

{ #category : 'tests - M4 schema & lowering' }
LLVMAOTOfflineParityTest >> testM9bRuntimeBridgeAtCacheLookupClassTagGuard [

	| jitLayout noJitLayout repoRoot rbRef rbText |
	jitLayout := LLVMTargetLayout defaultNativeX86_64LinuxWithJIT.
	noJitLayout := LLVMTargetLayout defaultNativeX86_64NoJIT.
	self assert: jitLayout offAotArrayClassIdx equals: 440.
	self assert: noJitLayout offAotArrayClassIdx equals: 320.

	self
		should: [
			self
				pharoVmRepoRootForEnvValue: '/nonexistent_pharo_vm_repo_root_m9c'
				workingDirectory: FileLocator workingDirectory asFileReference ]
		raise: TestFailure.

	repoRoot := self pharoVmRepoRootOrNil.
	repoRoot ifNil: [ self skip: 'No pharo-vm checkout' ].
	rbRef := repoRoot / 'src' / 'llvmir' / 'src' / 'runtime_bridge.inc'.
	self assert: rbRef exists.

	rbText := rbRef readStreamEncoded: 'utf8' do: [ :rs | rs contents ].
	self assert: (rbText includesSubstring: 'llvmir_aot_populate_at_cache(Oop rcvr, Oop sel, sqIntptr_t pf, uint32_t lookup_class_tag)').
	self assert: (rbText includesSubstring: 'if (ci == 0U || ci == SPUR_FWD_PUN || ci == SPUR_CLASS_CONTEXT_IDX || ci != lookup_class_tag) return;').
	self assert: (rbText includesSubstring: 'uint32_t class_before = (uint32_t)arg_mc_entry[MethodCacheClass];').
	self assert: (rbText includesSubstring: 'llvmir_aot_populate_at_cache(rcvr_before, sel_before, pf, class_before);').
	self assert: (rbText includesSubstring: 'llvmir_aot_populate_at_cache(rcvr_before, arg_selector, (sqIntptr_t)primitiveFunctionPointer, arg_class_tag);')
]

{ #category : 'tests - M4 schema & lowering' }
LLVMAOTOfflineParityTest >> testM9cSharedClosureHelpersIdempotentmaxEntriesCapAndUnroll4Dump [

	| freshMod freshIr execDefs freshExecOnly profUnroll irUnroll entries513 prof513 t0 elapsed profFiltered irFiltered |
	"1. M3: LLVMAOTSharedClosureHelpers idempotency on brand-new empty modules (without pre-seeded @orc_send_probe)"
	freshMod := LLVMModule named: 'fresh'.
	freshMod targetTriple: 'x86_64-unknown-linux-gnu'.
	LLVMAOTSharedClosureHelpers
		emitSharedHelpersOn: freshMod
		layout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT.
	LLVMAOTSharedClosureHelpers
		emitSharedHelpersOn: freshMod
		layout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT.
	self assert: (freshMod functions count: [ :fn | fn name = 'llvmir_aot_exec_closure' ]) equals: 1.
	self assert: (freshMod functions count: [ :fn | fn name = 'llvmir_aot_scan_leaf' ]) equals: 1.
	self assert: (freshMod functions count: [ :fn | fn name = 'llvmir_aot_eval_leaf' ]) equals: 1.
	self assert: (freshMod functions count: [ :fn | fn name = 'orc_send_probe' ]) equals: 1.
	freshIr := LLVMIRPrinter printModule: freshMod.
	execDefs := freshIr lines select: [ :ln |
		            ln beginsWith: 'define internal i64 @llvmir_aot_exec_closure(' ].
	self assert: execDefs size equals: 1.
	(self parsePass3ModuleIR: freshIr) at: #functions ifPresent: [ :fns |
		fns valuesDo: [ :fnDict |
			self
				assertValidFunctionCFGAndPhiPlacement: fnDict
				maxMetadataId: freshMod metadataNodes size - 1 ] ].

	freshExecOnly := LLVMModule named: 'fresh_exec_only'.
	LLVMAOTSharedClosureHelpers
		emitExecClosureOn: freshExecOnly
		layout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT.
	self assert: (freshExecOnly functions count: [ :fn | fn name = 'llvmir_aot_exec_closure' ]) equals: 1.

	"2. Hard maxEntries = 512 cap & <1ms up-front rejection before lowering"
	self assert: LLVMAOTProfileCompiler maxEntries equals: 512.
	{ 513. 1000. -1. '512'. true } do: [ :badMax |
		self assertSchemaError: [
			LLVMAOTProfileCompiler
				compileProfileDictionary: (Dictionary new
						 at: 'format_version' put: 1;
						 at: 'methods' put: #(  );
						 yourself)
				targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT
				options: (Dictionary new at: #maxEntries put: badMax; yourself) ] ].

	entries513 := (1 to: 513) collect: [ :idx |
		              self
			              makeEntryNamed: 'CapBench>>#m' , idx asString , ':'
			              id: 'm_' , idx asString
			              bytecodes: self byteSumBc
			              numArgs: 1
			              numTemps: 3
			              numLiterals: 2
			              extra: nil ].
	prof513 := Dictionary new
		           at: 'format_version' put: 1;
		           at: 'methods' put: entries513 asArray;
		           yourself.
	t0 := Time millisecondClockValue.
	self assertSchemaError: [
		LLVMAOTProfileCompiler
			compileProfileDictionary: prof513
			targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT ].
	elapsed := Time millisecondsSince: t0.
	self
		assert: elapsed < 250
		description: '513-entry profile should fail up-front before lowering 512 methods, took ' , elapsed asString , 'ms'.

	"Post-target-filtering count check: 3 entries (1 wasm-only + 2 native) fits maxEntries=2 on native"
	profFiltered := Dictionary new
		                at: 'format_version' put: 1;
		                at: 'methods' put: {
				                (self makeEntryNamed: 'CapF>>#n1:' id: 'm_n1' bytecodes: self smiSumBc numArgs: 1 numTemps: 3 numLiterals: 2 extra: (Dictionary new at: 'aot_target' put: 'native'; yourself)).
				                (self makeEntryNamed: 'CapF>>#w1:' id: 'm_w1' bytecodes: self smiSumBc numArgs: 1 numTemps: 3 numLiterals: 2 extra: (Dictionary new at: 'aot_target' put: 'wasm'; yourself)).
				                (self makeEntryNamed: 'CapF>>#n2:' id: 'm_n2' bytecodes: self floatArithBc numArgs: 2 numTemps: 2 numLiterals: 2 extra: (Dictionary new at: 'aot_target' put: 'native'; yourself)) };
		                yourself.
	irFiltered := LLVMAOTProfileCompiler
		              compileProfileDictionary: profFiltered
		              targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT
		              options: (Dictionary new at: #maxEntries put: 2; yourself).
	self assert: (irFiltered includesSubstring: '@llvmir_aot_table_count = dso_local constant i32 2, align 4').

	"3. C4 M4 4x loop-unroll dump + !prof weights in @llvmir_aot_arith_mixed and @llvmir_aot_float_box"
	profUnroll := Dictionary new
		              at: 'format_version' put: 1;
		              at: 'methods' put: {
				              (self
					               makeEntryNamed: 'UnrollBench>>#smiSumConst64'
					               id: 'm000_UnrollBench_smiSumConst64'
					               bytecodes: self smiSumConst64Bc
					               numArgs: 0
					               numTemps: 2
					               numLiterals: 2
					               extra: (Dictionary new at: 'aot_unroll' put: 4; yourself)).
				              (self
					               makeEntryNamed: 'UnrollBench>>#smiSum:'
					               id: 'm001_UnrollBench_smiSum'
					               bytecodes: self smiSumBc
					               numArgs: 1
					               numTemps: 3
					               numLiterals: 2
					               extra: (Dictionary new
							                at: 'specializations'
							                put: { (Dictionary new
									                 at: 'types' put: (Dictionary new at: '0' put: 'SmallInteger'; yourself);
									                 at: 'unroll' put: 4;
									                 yourself) };
							                yourself)) };
		              yourself.
	irUnroll := LLVMAOTProfileCompiler
		            compileProfileDictionary: profUnroll
		            targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT.
	self
		assertValidPass3ModuleIR: irUnroll
		target: #x86_64
		withJit: true
		address32: false
		debugInfo: false.
	self assert: (irUnroll includesSubstring: '!{!"llvm.loop.unroll.count", i32 4}').
	self assert: (irUnroll includesSubstring: 'br i1 %dok, label %chk_lhs, label %do_rt, !prof !0').
	self assert: (irUnroll includesSubstring: 'br i1 %l_send, label %do_send, label %lhs_ptr_num, !prof !0').
	self assert: (irUnroll includesSubstring: 'br i1 %l_isbf, label %chk_rhs, label %do_rt, !prof !0').
	self assert: (irUnroll includesSubstring: 'br i1 %ok, label %stay, label %bail_push, !prof !0').
	self dumpTestIR: irUnroll named: 'm4_unroll4_x86_64.ll'
]

{ #category : 'tests - M5 vectorization' }
LLVMAOTOfflineParityTest >> testM5NumericArrayTypesInAllowedSchema [

	#( 'Float32Array' 'Float64Array' 'WordArray' 'ByteArray' ) withIndexDo: [ :typeName :idx |
		| entry spec |
		self assert: (LLVMAOTMethodSpec allowedSpecTypes includes: typeName).
		self assert: (LLVMAOTSpecializationAndVectorPass vectorArrayTypes includes: typeName).
		entry := self
			         makeEntryNamed: 'M5Schema>>#vec_' , typeName , ':and:into:'
			         id: 'm00' , idx asString , '_schema_' , typeName
			         bytecodes: self m5FAddBc
			         numArgs: 3
			         numTemps: 5
			         numLiterals: 4
			         extra: (Dictionary new
					          at: 'specializations'
					          put: { (Dictionary new
							           at: 'types' put: (Dictionary new
									            at: '0' put: typeName;
									            at: '1' put: typeName;
									            at: '2' put: typeName;
									            yourself);
							           at: 'vectorize' put: true;
							           yourself) };
					          yourself).
		spec := LLVMAOTMethodSpec fromProfileRecord: entry.
		self assert: spec unroll isNil.
		self deny: spec vectorize.
		self assert: spec specializations size equals: 1.
		self assert: (spec specializations first at: 'vectorize') ]
]

{ #category : 'tests - M5 vectorization' }
LLVMAOTOfflineParityTest >> testM5StripMinedVectorizationReductionsRawSwapAndCrossISAVerify [

	| prof positiveIds negativeIds fastMathWords targets |
	prof := self buildM5ProfileDictionary.
	positiveIds := #(
		'm000_f32Add' 'm001_f32Scale' 'm002_f64Add' 'm003_f64Axpy' 'm004_f64Div'
		'm005_wordXor' 'm006_wordSum' 'm007_byteXor' 'm008_byteCount' 'm009_byteSum'
		'm020_f32PutLitToF64_strict' 'm021_f64ReluFloatZero' 'm022_sizeOnlySum' 'm023_rawSwap' ).
	negativeIds := #(
		'm010_f64Sum_reject' 'm011_byteOvf_reject' 'm012_f64VarDiv_reject'
		'm013_byteDivCmp_reject' 'm014_byteDivCmpPushInt_reject'
		'm015_byteDivToF64_reject' 'm016_byteDivToF64PushInt_reject'
		'm017_f64ReluIntZero_reject' 'm018_f32PutInt3ToF64_reject' 'm019_f32PutOneToF64_reject' ).
	fastMathWords := #( 'fast' 'contract' 'reassoc' 'nnan' 'ninf' 'nsz' 'arcp' 'afn' ).
	targets := {
		           #( #x86_64 #linux false true ).
		           #( #aarch64 #linux false true ).
		           #( #wasm64 #emscripten true false ) }.

	targets do: [ :cfg |
		| arch os addr32 withJit layout ir parsed funcs useJitOffs expF32 expF64 expWord fnM6 preM6 vabBlks fnSwap swapInner firstStoreIdx lastLoadIdx |
		arch := cfg first.
		os := cfg second.
		addr32 := cfg third.
		withJit := cfg fourth.
		layout := LLVMTargetLayout forArch: arch os: os withJIT: withJit address32: addr32.
		ir := LLVMAOTProfileCompiler compileProfileDictionary: prof targetLayout: layout.
		parsed := self
			          assertValidPass3ModuleIR: ir
			          target: arch
			          withJit: withJit
			          address32: addr32
			          debugInfo: false.
		arch == #x86_64 ifTrue: [
			| badBoundIr |
			self dumpTestIR: ir named: 'm5_vec_x86_64.ll'.
			"Verify strip-mined inner-loop verifier rejects an unbounded (>256) chunk cap"
			badBoundIr := ir copyReplaceAll: 'i64 256' with: 'i64 512'.
			self
				should: [
					self
						assertValidPass3ModuleIR: badBoundIr
						target: #x86_64
						withJit: true
						address32: false
						debugInfo: false ]
				raise: TestFailure ].
		arch == #aarch64 ifTrue: [ self dumpTestIR: ir named: 'm5_vec_aarch64.ll' ].
		arch == #wasm64 ifTrue: [ self dumpTestIR: ir named: 'm5_vec_wasm64_a32.ll' ].
		funcs := parsed at: #functions.

		"1. Every positive kernel emits strip-mined <=256 _vec_outer/_vec_inner with zero volatile & zero fast-math, plus M1 _vec_ev_stay guard chain"
		positiveIds do: [ :mid |
			| fn bOrder fnSuccs innerBlks outerBlks evStayBlks evStay hdrStr vecEntryBlk scalarHdr genHdr evStaySuccs outerText |
			fn := funcs at: 'llvmir_aot_fn_' , mid.
			bOrder := fn at: #blockOrder.
			fnSuccs := self buildCFGForFunction: fn.
			innerBlks := bOrder select: [ :b | b endsWith: '_vec_inner' ].
			outerBlks := bOrder select: [ :b | b endsWith: '_vec_outer' ].
			evStayBlks := bOrder select: [ :b | b endsWith: '_vec_ev_stay' ].
			self assert: innerBlks size equals: 1.
			self assert: outerBlks size equals: 1.
			self assert: evStayBlks size equals: 1.

			outerText := String streamContents: [ :s |
				             ((fn at: #blocks) at: outerBlks first) do: [ :ln | s nextPutAll: ln; lf ] ].
			self assert: (outerText includesSubstring: '256').

			((fn at: #blocks) at: innerBlks first) do: [ :ins |
				self deny: (ins includesSubstring: 'volatile').
				fastMathWords do: [ :fm |
					self deny: (self lineHasWordToken: fm in: ins) ] ].

			evStay := evStayBlks first.
			hdrStr := (evStay copyFrom: (evStay findString: 'pc_') + 3 to: (evStay findString: '_vec_ev_stay') - 1).
			vecEntryBlk := 'v1_pc_' , hdrStr , '_entry'.
			scalarHdr := 'v1_pc_' , hdrStr , '_scalar'.
			genHdr := 'pc_' , hdrStr , '_entry'.
			evStaySuccs := fnSuccs at: evStay.
			self deny: (evStaySuccs includes: outerBlks first) description: mid , ' _vec_ev_stay must never jump directly to _vec_outer'.
			self deny: (evStaySuccs includes: vecEntryBlk) description: mid , ' _vec_ev_stay must never jump directly to _vec_entry without type guards'.
			self deny: (((fn at: #blocks) at: evStay) last = ('br label %' , genHdr)).
			self
				assertGuardChainFrom: evStay
				toPass: scalarHdr
				andFail: genHdr
				inFunction: fn
				loadsAll: #( 'load i64, ptr %tmp.0' )
				description: mid , ' M1 _vec_ev_stay poll-resume guard' ].

		"2. Negative kernels MUST NOT emit any _vec_ blocks"
		negativeIds do: [ :mid |
			| fn vecBlks |
			fn := funcs at: 'llvmir_aot_fn_' , mid.
			vecBlks := (fn at: #blockOrder) select: [ :b | b includesSubstring: '_vec_' ].
			self assert: vecBlks isEmpty description: mid , ' unexpectedly vectorized' ].

		"3. C2 float_strict preheader guards: uf_sf present, ZERO uf_smi in vector preheader"
		#( 'm020_f32PutLitToF64_strict' 'm021_f64ReluFloatZero' ) do: [ :mid |
			| fn outerB entryB scalarB preBlks |
			fn := funcs at: 'llvmir_aot_fn_' , mid.
			outerB := (fn at: #blockOrder) detect: [ :b | b endsWith: '_vec_outer' ].
			entryB := (outerB copyFrom: 1 to: outerB size - '_vec_outer' size) , '_entry'.
			scalarB := (outerB copyFrom: 1 to: outerB size - '_vec_outer' size) , '_scalar'.
			preBlks := self
				           collectSubgraphBlocksFrom: entryB
				           stoppingAt: (Set with: outerB with: scalarB)
				           inFunction: fn.
			self assert: (preBlks anySatisfy: [ :b | b beginsWith: 'uf_sf' ]).
			self deny: (preBlks anySatisfy: [ :b | b beginsWith: 'uf_smi' ]) ].

		"4. m6 size-only array in m022_sizeOnlySum gets NO n<=len bounds check (only 1 vab_ok block)"
		fnM6 := funcs at: 'llvmir_aot_fn_m022_sizeOnlySum'.
		preM6 := self
			         collectSubgraphBlocksFrom: 'v1_pc_5_entry'
			         stoppingAt: (Set with: 'v1_pc_5_vec_outer' with: 'v1_pc_5_scalar')
			         inFunction: fnM6.
		vabBlks := preM6 select: [ :b | b beginsWith: 'vab_ok' ].
		self assert: vabBlks size equals: 1.

		"5. RAW 2-array swap safety: preheader emits vna_ok non-alias check, and ALL loads precede ALL stores in _vec_inner"
		fnSwap := funcs at: 'llvmir_aot_fn_m023_rawSwap'.
		self assert: ((fnSwap at: #blockOrder) anySatisfy: [ :b | b beginsWith: 'vna_ok' ]).
		swapInner := (fnSwap at: #blocks) at: ((fnSwap at: #blockOrder) detect: [ :b | b endsWith: '_vec_inner' ]).
		lastLoadIdx := 0.
		firstStoreIdx := swapInner size + 1.
		swapInner withIndexDo: [ :ins :idx |
			(ins includesSubstring: ' = load ') ifTrue: [
				self assert: (ins includesSubstring: '!alias.scope !').
				self assert: (ins includesSubstring: '!noalias !').
				lastLoadIdx := idx ].
			(ins beginsWith: 'store ') ifTrue: [
				self assert: (ins includesSubstring: '!alias.scope !').
				self assert: (ins includesSubstring: '!noalias !').
				firstStoreIdx := firstStoreIdx min: idx ] ].
		self assert: lastLoadIdx > 0.
		self assert: firstStoreIdx <= swapInner size.
		self assert: lastLoadIdx < firstStoreIdx.

		"6. WordArray lazy adoption, bitXor selector guard, and HotState offsets"
		useJitOffs := withJit and: [ arch ~~ #wasm64 ].
		expF32 := useJitOffs ifTrue: [ 456 ] ifFalse: [ 336 ].
		expF64 := useJitOffs ifTrue: [ 460 ] ifFalse: [ 340 ].
		expWord := useJitOffs ifTrue: [ 464 ] ifFalse: [ 344 ].
		self assert: (ir includesSubstring: 'getelementptr inbounds i8, ptr %vm, i64 ' , expF32 asString).
		self assert: (ir includesSubstring: 'getelementptr inbounds i8, ptr %vm, i64 ' , expF64 asString).
		self assert: (ir includesSubstring: 'getelementptr inbounds i8, ptr %vm, i64 ' , expWord asString).
		self assert: (ir includesSubstring: '@llvmir_aot_try_adopt_word_ci(').
		self assert: (ir includesSubstring: '@llvmir_aot_is_bitxor_sel(') ]
]

{ #category : 'tests - M7 known sends & pinning' }
LLVMAOTOfflineParityTest >> testM7AllElevenLayerBKnownSendsCrossTargetVerify [

	| prof configs |
	prof := Dictionary new
		        at: 'format_version' put: 1;
		        at: 'methods' put: {
				        (self
					         makeEntryNamed: 'M7All>>#byteCopy:into:n:'
					         id: 'm000_M7All_byteCopy'
					         bytecodes: self p1ByteLoopBc
					         numArgs: 3
					         numTemps: 4
					         numLiterals: 4
					         extra: (Dictionary new
							          at: 'known_send_literals' put: #( #( 0 'byteAt:' ) #( 1 'byteAt:put:' ) );
							          at: 'specializations'
							          put: { (Dictionary new
									           at: 'types' put: (Dictionary new
											            at: '0' put: 'ByteString';
											            at: '1' put: 'ByteArray';
											            at: '2' put: 'SmallInteger';
											            yourself);
									           yourself) };
							          yourself)).
				        (self
					         makeEntryNamed: 'M7All>>#basicCopy:into:at:'
					         id: 'm001_M7All_basicCopy'
					         bytecodes: self p1BasicAtBc
					         numArgs: 3
					         numTemps: 3
					         numLiterals: 4
					         extra: (Dictionary new
							          at: 'known_send_literals' put: #( #( 0 'basicAt:' ) #( 1 'basicAt:put:' ) );
							          at: 'specializations'
							          put: {
									          (Dictionary new
										           at: 'types' put: (Dictionary new
												            at: '0' put: 'Array';
												            at: '1' put: 'Array';
												            at: '2' put: 'SmallInteger';
												            yourself);
										           yourself).
									          (Dictionary new
										           at: 'types' put: (Dictionary new
												            at: '0' put: 'WordArray';
												            at: '1' put: 'WordArray';
												            at: '2' put: 'SmallInteger';
												            yourself);
										           yourself) };
							          yourself)).
				        (self
					         makeEntryNamed: 'M7All>>#intOps:b:c:'
					         id: 'm002_M7All_intOps'
					         bytecodes: self p3IntOpsBc
					         numArgs: 3
					         numTemps: 3
					         numLiterals: 6
					         extra: (Dictionary new
							          at: 'known_send_literals'
							          put: #( #( 0 'bitXor:' ) #( 1 'min:' ) #( 2 'max:' ) #( 3 'between:and:' ) );
							          at: 'specializations'
							          put: { (Dictionary new
									           at: 'types' put: (Dictionary new
											            at: '0' put: 'SmallInteger';
											            at: '1' put: 'SmallInteger';
											            at: '2' put: 'SmallInteger';
											            yourself);
									           yourself) };
							          yourself)).
				        (self
					         makeEntryNamed: 'M7All>>#floatOps:f:'
					         id: 'm003_M7All_floatOps'
					         bytecodes: self p3FloatOpsBc
					         numArgs: 2
					         numTemps: 2
					         numLiterals: 6
					         extra: (Dictionary new
							          at: 'known_send_literals'
							          put: #( #( 0 'asFloat' ) #( 1 'squared' ) #( 2 'sqrt' ) #( 3 'min:' ) #( 4 'max:' ) );
							          at: 'specializations'
							          put: { (Dictionary new
									           at: 'types' put: (Dictionary new
											            at: '0' put: 'SmallInteger';
											            at: '1' put: 'SmallFloat64';
											            yourself);
									           yourself) };
							          yourself)) };
		        yourself.

	configs := {
		           #( #x86_64 #linux false true 468 ).
		           #( #x86_64 #linux false false 348 ).
		           #( #aarch64 #linux false true 468 ).
		           #( #wasm64 #emscripten true false 348 ) }.

	configs do: [ :cfg |
		| arch os addr32 withJit expSelFlagsOff layout ir |
		arch := cfg first.
		os := cfg second.
		addr32 := cfg third.
		withJit := cfg fourth.
		expSelFlagsOff := cfg fifth.
		layout := LLVMTargetLayout forArch: arch os: os withJIT: withJit address32: addr32.
		ir := LLVMAOTProfileCompiler compileProfileDictionary: prof targetLayout: layout.
		self
			assertValidPass3ModuleIR: ir
			target: arch
			withJit: withJit
			address32: addr32
			debugInfo: false.
		(arch == #x86_64 and: [ withJit ]) ifTrue: [
			self dumpTestIR: ir named: 'm7_all11_x86_64.ll' ].
		arch == #aarch64 ifTrue: [
			self dumpTestIR: ir named: 'm7_all11_aarch64.ll' ].
		arch == #wasm64 ifTrue: [
			self dumpTestIR: ir named: 'm7_all11_wasm64_a32.ll' ].
		self assert: (ir includesSubstring: '@llvmir_aot_ksel = external global [16 x i64], align 8').
		self assert: (ir includesSubstring: '@llvmir_aot_verify_ksel(').
		self assert: (ir includesSubstring: '@llvm.sqrt.f64(').
		self assert: (ir includesSubstring: 'getelementptr inbounds i8, ptr %vm, i64 ' , expSelFlagsOff asString).
		0 to: 10 do: [ :k |
			self
				assert: (ir includesSubstring: ', i32 ' , k asString , ')')
				description: 'Missing Layer B kindId ' , k asString , ' on ' , arch asString ] ]
]

{ #category : 'tests - M7 known sends & pinning' }
LLVMAOTOfflineParityTest >> testM7AutoPinPolicySelectivePinning [

	| entries prof idToName irAuto tbl byName expectedPinned expectedUnpinned fastIr fastTbl repoRoot m6Ref |
	entries := self representativePinningEntries.
	prof := Dictionary new
		        at: 'format_version' put: 1;
		        at: 'methods' put: entries;
		        yourself.
	idToName := Dictionary new.
	entries do: [ :e | idToName at: (e at: 'id') put: (e at: 'name') ].

	irAuto := LLVMAOTProfileCompiler
		          compileProfileDictionary: prof
		          targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT
		          options: (Dictionary new at: #pinPolicy put: #auto; yourself).
	self
		assertValidPass3ModuleIR: irAuto
		target: #x86_64
		withJit: true
		address32: false
		debugInfo: false.
	tbl := self parseAotTableEntriesFrom: irAuto.
	byName := Dictionary new.
	tbl do: [ :row | byName at: (idToName at: row first) put: { row second. row third } ].

	expectedPinned := #(
		'RTPackedTreeCollection>>#hilbertX:y:'
		'RTreeCollection>>#hilbertX:y:order:'
		'SimdCSVSmalltalk>>#integer'
		'ModernCairoStamps class>>#segmentDistanceX:y:x1:y1:x2:y2:'
		'FzfNormalizer class>>#isPureAscii:' ).
	expectedPinned do: [ :nm |
		| pair |
		pair := byName at: nm.
		self assert: pair second = 1 description: 'Expected pin=1 for ' , nm.
		self assert: (pair first bitAnd: 8) equals: 8 ].

	expectedUnpinned := #(
		'ModernCairoStamps class>>#premultipliedWordAlpha:red:green:blue:'
		'OversizedLoop>>#over256:'
		'SendHeavy>>#loopWithSend:cb:' ).
	expectedUnpinned do: [ :nm |
		| pair |
		pair := byName at: nm.
		self assert: pair second = 0 description: 'Expected pin=0 for ' , nm.
		self assert: (pair first bitAnd: 8) equals: 0 ].

	"Live fast-loop methods: inject:into:, associationsDo:, and keysAndValuesDo: are pinned under static batch #auto (matching the former lower_pass3_aot.py fl_inj_chk/fl_ado_chk/fl_kvd_chk), while do: and to:do: are unpinned"
	fastIr := LLVMAOTProfileCompiler
		          compileMethods: {
				          (Collection >> #inject:into:).
				          (Dictionary >> #associationsDo:).
				          (Dictionary >> #keysAndValuesDo:).
				          (SequenceableCollection >> #do:).
				          (Number >> #to:do:) }
		          targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT
		          options: (Dictionary new at: #pinPolicy put: #auto; yourself).
	self
		assertValidPass3ModuleIR: fastIr
		target: #x86_64
		withJit: true
		address32: false
		debugInfo: false.
	#( 'llvmir_aot_exec_closure' 'llvmir_aot_scan_leaf' 'llvmir_aot_eval_leaf' ) do: [ :helperSym |
		self
			assert: (fastIr includesSubstring: '@' , helperSym , '(')
			description: 'Expected shared Pass-3 closure helper @' , helperSym ].
	self
		assert: (fastIr includesSubstring: 'i32 123, label %op_send_sp1')
		description: 'SistaV1 special send 123 (#do:) must dispatch with 1 arg'.
	self
		assert: (fastIr includesSubstring: 'i32 124, label %op_send_sp0')
		description: 'SistaV1 special send 124 (#new) must dispatch with 0 args'.
	self
		assert: (fastIr includesSubstring: 'i32 125, label %op_send_sp1')
		description: 'SistaV1 special send 125 (#new:) must dispatch with 1 arg'.
	self
		assert: (fastIr includesSubstring: 'br i1 %sp_is_nil, label %bail_generic, label %send_sp_ok')
		description: 'Special selector send must bail when image SpecialSelectors slot is nil (e.g. Pharo 15 op 119)'.
	fastTbl := self parseAotTableEntriesFrom: fastIr.
	self assert: fastTbl size equals: 5.
	1 to: 3 do: [ :idx |
		| row |
		row := fastTbl at: idx.
		self assert: row third equals: 1.
		self assert: (row second bitAnd: 8) equals: 8 ].
	4 to: 5 do: [ :idx |
		| row |
		row := fastTbl at: idx.
		self assert: row third equals: 0.
		self assert: (row second bitAnd: 8) equals: 0 ].

	"When aot_batteries_m6.json is readable, verify exact 8-method pinning set on the full 180-method M6 profile"
	repoRoot := self pharoVmRepoRootOrNil.
	repoRoot ifNil: [ self skip: 'No pharo-vm checkout' ].
	m6Ref := repoRoot / 'src' / 'llvmir' / 'profiles' / 'aot_batteries_m6.json'.
	self assert: m6Ref exists.
	[
		| m6Prof m6Map m6Ir m6Tbl m6ByName expectedM6Pinned actualM6Pinned |
		m6Prof := LLVMAOTProfileAuditor parseJSONString:
			          (m6Ref readStreamEncoded: 'utf8' do: [ :rs | rs contents ]).
		m6Map := Dictionary new.
		(m6Prof at: 'methods') do: [ :m | m6Map at: (m at: 'id') put: (m at: 'name') ].
		m6Ir := LLVMAOTProfileCompiler
			        compileProfileDictionary: m6Prof
			        targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT
			        options: (Dictionary new at: #pinPolicy put: #auto; yourself).
		#(
			'llvmir_aot_exec_closure'
			'llvmir_aot_scan_leaf'
			'llvmir_aot_eval_leaf'
			'llvmir_aot_arith_mixed'
			'llvmir_aot_float_box' ) do: [ :helperSym |
			self
				assert: (m6Ir includesSubstring: '@' , helperSym , '(')
				description: 'Expected shared Pass-3 helper @' , helperSym , ' in M6 module' ].
		m6Tbl := self parseAotTableEntriesFrom: m6Ir.
		self assert: m6Tbl size equals: 180.
		m6ByName := Dictionary new.
		m6Tbl do: [ :row | m6ByName at: (m6Map at: row first) put: { row second. row third } ].
		expectedM6Pinned := #(
			'Collection>>#inject:into:'
			'Dictionary>>#associationsDo:'
			'Dictionary>>#keysAndValuesDo:'
			'RTPackedTreeCollection>>#hilbertX:y:'
			'RTreeCollection>>#hilbertX:y:order:'
			'SimdCSVSmalltalk>>#integer'
			'ModernCairoStamps class>>#segmentDistanceX:y:x1:y1:x2:y2:'
			'FzfNormalizer class>>#isPureAscii:' ) asSet.
		actualM6Pinned := (m6ByName keys select: [ :nm | (m6ByName at: nm) second = 1 ]) asSet.
		self assert: actualM6Pinned size equals: 8.
		self assert: actualM6Pinned equals: expectedM6Pinned.
		expectedM6Pinned do: [ :nm |
			self assert: ((m6ByName at: nm) first bitAnd: 8) equals: 8 ].
		#(
			'SimdCSVNumbers class>>#integerFrom:'
			'ModernCairoStamps class>>#premultipliedWordAlpha:red:green:blue:'
			'FzfAlgorithm>>#fuzzyMatchV2:pattern:caseSensitive:normalize:forward:withPositions:slab:'
			'FzfAlgorithm>>#fuzzyMatchV2MatrixAndBacktracePattern:h0:c0:b:f:t:firstIdx:lastIdx:forward:withPositions:slab:'
			'FzfAlgorithm>>#asciiFuzzyBoundsFor:pattern:caseSensitive:normalize:'
			'FzfAlgorithm>>#calculateScore:pattern:start:end:caseSensitive:normalize:withPositions:'
			'SimdCSVSmalltalk>>#scan' ) do: [ :nm |
			self assert: (m6ByName at: nm) second equals: 0 ] ] value
]

{ #category : 'tests - M7 known sends & pinning' }
LLVMAOTOfflineParityTest >> testM7BackwardCompatExistingProfiles [

	| compatEntry spec repoRoot |
	compatEntry := self
		               makeEntryNamed: 'Compat>>#smiSum:'
		               id: 'm000_Compat_smiSum'
		               bytecodes: self smiSumBc
		               numArgs: 1
		               numTemps: 3
		               numLiterals: 2
		               extra: nil.
	self deny: (compatEntry includesKey: 'known_send_literals').
	spec := LLVMAOTMethodSpec fromProfileRecord: compatEntry.
	self assert: spec knownSendMap isEmpty.

	repoRoot := self pharoVmRepoRootOrNil.
	repoRoot ifNil: [ self skip: 'No pharo-vm checkout' ].
	#( 'aot_core_profile.json' 'aot_batteries_m6.json' ) do: [ :fname |
		| ref |
		ref := repoRoot / 'src' / 'llvmir' / 'profiles' / fname.
		ref exists ifTrue: [
			| prof |
			prof := LLVMAOTProfileAuditor parseJSONString:
				        (ref readStreamEncoded: 'utf8' do: [ :rs | rs contents ]).
			self assert: (prof at: 'methods') isNotEmpty.
			(prof at: 'methods') do: [ :m |
				| ms |
				ms := LLVMAOTMethodSpec fromProfileRecord: m.
				LLVMSistaDecoder decodeBytecodes: ms bytecodes ] ] ]
]

{ #category : 'tests - M7 known sends & pinning' }
LLVMAOTOfflineParityTest >> testM7HilbertHotLoopZeroResidualSends [

	| hilbert prof ir parsed fn v1Blocks |
	hilbert := self hilbertProfileEntry.
	prof := Dictionary new
		        at: 'format_version' put: 1;
		        at: 'methods' put: { hilbert };
		        yourself.
	ir := LLVMAOTProfileCompiler
		      compileProfileDictionary: prof
		      targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT.
	parsed := self
		          assertValidPass3ModuleIR: ir
		          target: #x86_64
		          withJit: true
		          address32: false
		          debugInfo: false.
	self dumpTestIR: ir named: 'm7_hilbert_x86_64.ll'.
	fn := (parsed at: #functions) at: 'llvmir_aot_fn_' , (hilbert at: 'id').
	v1Blocks := (fn at: #blockOrder) select: [ :b | b beginsWith: 'v1_' ].
	self assert: v1Blocks isNotEmpty.
	v1Blocks do: [ :blk |
		((fn at: #blocks) at: blk) do: [ :ins |
			self
				deny: ((ins includesSubstring: '@orc_send_probe(')
					 or: [ (ins includesSubstring: '@llvmir_rt_aot_send_miss(')
					 or: [ ins includesSubstring: '@llvmir_aot_send_' ] ])
				description: 'Unexpected residual send inside v1 Hilbert block ' , blk , ': ' , ins ] ]
]

{ #category : 'tests - M7 known sends & pinning' }
LLVMAOTOfflineParityTest >> testM7KnownSendKindsAndRuntimeBridgeCEnumParity [

	| kinds repoRoot rbRef cSrc startIdx endIdx enumBody cEntries cCount |
	kinds := LLVMAOTRuntimeABI knownSendKinds.
	self assert: kinds size equals: 11.
	kinds withIndexDo: [ :assoc :oneIdx |
		| sel kindId nargs colonCount |
		sel := assoc key.
		kindId := assoc value key.
		nargs := assoc value value.
		self assert: kindId equals: oneIdx - 1.
		colonCount := sel asString count: [ :ch | ch = $: ].
		self assert: colonCount equals: nargs ].

	repoRoot := self pharoVmRepoRootOrNil.
	repoRoot ifNil: [ self skip: 'No pharo-vm checkout' ].
	rbRef := repoRoot / 'src' / 'llvmir' / 'src' / 'runtime_bridge.inc'.
	self assert: rbRef exists.

	cSrc := rbRef readStreamEncoded: 'utf8' do: [ :rs | rs contents ].
	startIdx := cSrc findString: 'LLVMIR_KSEL_BYTE_AT'.
	self assert: startIdx > 0 description: 'Could not find LLVMIR_KSEL_* enum in runtime_bridge.inc'.
	endIdx := cSrc findString: '};' startingAt: startIdx.
	self assert: endIdx > startIdx.
	enumBody := cSrc copyFrom: startIdx to: endIdx - 1.

	cEntries := Dictionary new.
	cCount := nil.
	enumBody lines do: [ :ln |
		| s kIdx eqIdx |
		s := ln trimBoth.
		kIdx := s findString: 'LLVMIR_KSEL_'.
		eqIdx := s indexOf: $=.
		(kIdx > 0 and: [ eqIdx > kIdx ]) ifTrue: [
			| cname rhs dStart dEnd val |
			cname := (s copyFrom: kIdx to: eqIdx - 1) trimBoth.
			rhs := (s copyFrom: eqIdx + 1 to: s size) trimBoth.
			dStart := 1.
			[ dStart <= rhs size and: [ (rhs at: dStart) isDigit not ] ] whileTrue: [ dStart := dStart + 1 ].
			dEnd := dStart.
			[ dEnd <= rhs size and: [ (rhs at: dEnd) isDigit ] ] whileTrue: [ dEnd := dEnd + 1 ].
			self assert: dEnd > dStart.
			val := (rhs copyFrom: dStart to: dEnd - 1) asInteger.
			cname = 'LLVMIR_KSEL_COUNT'
				ifTrue: [ cCount := val ]
				ifFalse: [
					| q1 q2 selStr |
					q1 := rhs indexOf: $".
					q2 := rhs indexOf: $" startingAt: q1 + 1.
					self assert: (q1 > 0 and: [ q2 > q1 ]) description: 'Missing selector comment on ' , cname.
					selStr := rhs copyFrom: q1 + 1 to: q2 - 1.
					cEntries at: selStr asSymbol put: val ] ] ].

	self assert: cCount equals: kinds size.
	self assert: cEntries size equals: kinds size.
	kinds do: [ :assoc |
		self assert: (cEntries includesKey: assoc key).
		self assert: (cEntries at: assoc key) equals: assoc value key ]
]

{ #category : 'tests - M7 known sends & pinning' }
LLVMAOTOfflineParityTest >> testM7KnownSendLiteralsMalformedDropEmitsZeroVerifyKselInIR [

	| eValid ws irValid eEmpty irEmpty badCases |
	eValid := self
		          makeEntryNamed: 'M7Norm>>#a:b:c:'
		          id: 'm000_M7Norm_abc'
		          bytecodes: self p3IntOpsBc
		          numArgs: 3
		          numTemps: 3
		          numLiterals: 6
		          extra: (Dictionary new
				           at: 'known_send_literals'
				           put: #( #( 3 'between:and:' ) #( 0 'bitXor:' ) #( 0 'bitXor:' ) #( 1 'min:' ) );
				           yourself).
	ws := WriteStream on: String new.
	irValid := LLVMAOTProfileCompiler
		           compileProfileDictionary: (Dictionary new
				            at: 'format_version' put: 1;
				            at: 'methods' put: { eValid };
				            yourself)
		           targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT
		           options: (Dictionary new at: #warningStream put: ws; yourself).
	self assert: ws contents isEmpty.
	self assert: (irValid includesSubstring: 'call preserve_mostcc i32 @llvmir_aot_verify_ksel(').

	eEmpty := self
		          makeEntryNamed: 'M7Norm>>#empty:'
		          id: 'm000_M7Norm_empty'
		          bytecodes: self p3IntOpsBc
		          numArgs: 3
		          numTemps: 3
		          numLiterals: 6
		          extra: (Dictionary new at: 'known_send_literals' put: #(  ); yourself).
	ws := WriteStream on: String new.
	irEmpty := LLVMAOTProfileCompiler
		           compileProfileDictionary: (Dictionary new
				            at: 'format_version' put: 1;
				            at: 'methods' put: { eEmpty };
				            yourself)
		           targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT
		           options: (Dictionary new at: #warningStream put: ws; yourself).
	self assert: ws contents isEmpty.
	self deny: ((irEmpty includesSubstring: 'call i32 @llvmir_aot_verify_ksel(') or: [
		 irEmpty includesSubstring: 'call preserve_mostcc i32 @llvmir_aot_verify_ksel(' ]).

	badCases := {
		            'not-a-list'.
		            #( #( 0 ) ).
		            { { true. 'bitXor:' } }.
		            #( #( -1 'bitXor:' ) ).
		            #( #( 6 'bitXor:' ) ).
		            #( #( 0 'notWhitelisted:' ) ).
		            #( #( 0 'bitXor:' ) #( 0 'min:' ) ) }.
	badCases withIndexDo: [ :bad :idx |
		| eb mid warn irBad |
		mid := 'm00' , idx asString , '_M7Bad'.
		eb := self
			      makeEntryNamed: 'M7Bad>>#x:y:z:'
			      id: mid
			      bytecodes: self p3IntOpsBc
			      numArgs: 3
			      numTemps: 3
			      numLiterals: 6
			      extra: (Dictionary new at: 'known_send_literals' put: bad; yourself).
		warn := WriteStream on: String new.
		irBad := LLVMAOTProfileCompiler
			         compileProfileDictionary: (Dictionary new
					          at: 'format_version' put: 1;
					          at: 'methods' put: { eb };
					          yourself)
			         targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT
			         options: (Dictionary new at: #warningStream put: warn; yourself).
		self assert: (warn contents includesSubstring: 'WARNING: dropping malformed known_send_literals').
		self assert: (irBad includesSubstring: '@llvmir_aot_fn_' , mid).
		self deny: ((irBad includesSubstring: 'call i32 @llvmir_aot_verify_ksel(') or: [
			 irBad includesSubstring: 'call preserve_mostcc i32 @llvmir_aot_verify_ksel(' ]) ]
]

{ #category : 'tests - M7 known sends & pinning' }
LLVMAOTOfflineParityTest >> testM7KnownSendLiteralsParsingAndAllOrNothingMalformedDrop [

	| ws eAbsent sAbsent eValid sValid eEmpty sEmpty badCases |
	eAbsent := self
		           makeEntryNamed: 'M7Uncond>>#absent:'
		           id: 'm000_absent'
		           bytecodes: self p3IntOpsBc
		           numArgs: 3
		           numTemps: 3
		           numLiterals: 6
		           extra: nil.
	ws := WriteStream on: String new.
	sAbsent := LLVMAOTMethodSpec fromProfileRecord: eAbsent warningStream: ws.
	self assert: sAbsent knownSendMap isEmpty.
	self assert: ws contents isEmpty.

	eValid := self
		          makeEntryNamed: 'M7Uncond>>#valid:'
		          id: 'm001_valid'
		          bytecodes: self p3IntOpsBc
		          numArgs: 3
		          numTemps: 3
		          numLiterals: 6
		          extra: (Dictionary new
				           at: 'known_send_literals'
				           put: #( #( 3 'between:and:' ) #( 0 'bitXor:' ) #( 0 'bitXor:' ) #( 1 'min:' ) );
				           yourself).
	ws := WriteStream on: String new.
	sValid := LLVMAOTMethodSpec fromProfileRecord: eValid warningStream: ws.
	self assert: ws contents isEmpty.
	self assert: sValid knownSendMap size equals: 3.
	self assert: (sValid knownSendMap at: 0) equals: { #bitXor:. 4. 1 }.
	self assert: (sValid knownSendMap at: 1) equals: { #min:. 5. 1 }.
	self assert: (sValid knownSendMap at: 3) equals: { #between:and:. 7. 2 }.

	eEmpty := self
		          makeEntryNamed: 'M7Uncond>>#empty:'
		          id: 'm002_empty'
		          bytecodes: self p3IntOpsBc
		          numArgs: 3
		          numTemps: 3
		          numLiterals: 6
		          extra: (Dictionary new at: 'known_send_literals' put: #(  ); yourself).
	ws := WriteStream on: String new.
	sEmpty := LLVMAOTMethodSpec fromProfileRecord: eEmpty warningStream: ws.
	self assert: sEmpty knownSendMap isEmpty.
	self assert: ws contents isEmpty.

	badCases := {
		            'not-a-list'.
		            #( #( 0 ) ).
		            { { true. 'bitXor:' } }.
		            #( #( -1 'bitXor:' ) ).
		            #( #( 6 'bitXor:' ) ).
		            #( #( 0 'notWhitelisted:' ) ).
		            #( #( 0 'bitXor:' ) #( 0 'min:' ) ) }.
	badCases withIndexDo: [ :bad :idx |
		| eb warn sb |
		eb := self
			      makeEntryNamed: 'M7Uncond>>#bad:'
			      id: 'm01' , idx asString , '_bad'
			      bytecodes: self p3IntOpsBc
			      numArgs: 3
			      numTemps: 3
			      numLiterals: 6
			      extra: (Dictionary new at: 'known_send_literals' put: bad; yourself).
		warn := WriteStream on: String new.
		sb := LLVMAOTMethodSpec fromProfileRecord: eb warningStream: warn.
		self assert: sb knownSendMap isEmpty.
		self assert: (warn contents includesSubstring: 'WARNING: dropping malformed known_send_literals') ]
]

{ #category : 'tests - M7 known sends & pinning' }
LLVMAOTOfflineParityTest >> testM7WasmAndNativeNoJitFlagsParityWithPinPolicies [

	| checkProfile repoRoot m6Ref |
	checkProfile := [ :prof :expectedCount |
	                | irWasm irNoJit irM6 irNone tblWasm tblNoJit tblM6 tblNone |
	                irWasm := LLVMAOTProfileCompiler
		                          compileProfileDictionary: prof
		                          targetLayout: (LLVMTargetLayout forArch: #wasm64 os: #emscripten withJIT: false address32: true).
	                irNoJit := LLVMAOTProfileCompiler
		                           compileProfileDictionary: prof
		                           targetLayout: (LLVMTargetLayout forArch: #x86_64 os: #linux withJIT: false address32: false).
	                irM6 := LLVMAOTProfileCompiler
		                        compileProfileDictionary: prof
		                        targetLayout: (LLVMTargetLayout forArch: #x86_64 os: #linux withJIT: true address32: false)
		                        options: (Dictionary new at: #pinPolicy put: #m6; yourself).
	                irNone := LLVMAOTProfileCompiler
		                          compileProfileDictionary: prof
		                          targetLayout: (LLVMTargetLayout forArch: #x86_64 os: #linux withJIT: true address32: false)
		                          options: (Dictionary new at: #pinPolicy put: #none; yourself).

	                tblWasm := self parseAotTableEntriesFrom: irWasm.
	                tblNoJit := self parseAotTableEntriesFrom: irNoJit.
	                tblM6 := self parseAotTableEntriesFrom: irM6.
	                tblNone := self parseAotTableEntriesFrom: irNone.
	                self assert: tblWasm size equals: expectedCount.
	                self assert: tblNoJit size equals: expectedCount.
	                self assert: tblM6 size equals: expectedCount.
	                self assert: tblNone size equals: expectedCount.

	                1 to: expectedCount do: [ :i |
		                | rw rn rm rno |
		                rw := tblWasm at: i.
		                rn := tblNoJit at: i.
		                rm := tblM6 at: i.
		                rno := tblNone at: i.
		                self assert: rw first equals: rn first.
		                self assert: rw first equals: rm first.
		                self assert: rw first equals: rno first.
		                self assert: rw second equals: rn second.
		                self assert: (rw second bitAnd: 8) equals: 0.
		                self assert: rw third equals: 0.
		                self assert: rn third equals: 0.
		                self assert: (rm second bitAnd: 7) equals: rn second.
		                self assert: (rno second bitAnd: 7) equals: rn second.
		                self assert: ((rm second bitAnd: 8) ~= 0) equals: ((rm second bitAnd: 2) ~= 0).
		                self assert: rm third equals: ((rm second bitAnd: 2) ~= 0 ifTrue: [ 1 ] ifFalse: [ 0 ]).
		                self assert: (rno second bitAnd: 8) equals: 0.
		                self assert: rno third equals: 0 ] ].

	checkProfile
		value: (Dictionary new
				 at: 'format_version' put: 1;
				 at: 'methods' put: self representativePinningEntries;
				 yourself)
		value: 8.

	repoRoot := self pharoVmRepoRootOrNil.
	repoRoot ifNil: [ self skip: 'No pharo-vm checkout' ].
	m6Ref := repoRoot / 'src' / 'llvmir' / 'profiles' / 'aot_batteries_m6.json'.
	self assert: m6Ref exists.
	checkProfile
		value: (LLVMAOTProfileAuditor parseJSONString:
				 (m6Ref readStreamEncoded: 'utf8' do: [ :rs | rs contents ]))
		value: 180
]

{ #category : 'tests - M7 known sends & pinning' }
LLVMAOTOfflineParityTest >> testM8a514ByteLoopMethodLowersWithHighPcOsrAndVerifies [

	| loopTail bc514 entry prof ir parsed fn osrBlkText |
	loopTail := self p1ByteLoopBc.
	bc514 := (ByteArray new: 514 - loopTail size withAll: 95) , loopTail.
	self assert: bc514 size equals: 514.
	entry := self
		         makeEntryNamed: 'M8Cap>>#m514'
		         id: 'm000_M8Cap_m514'
		         bytecodes: bc514
		         numArgs: 3
		         numTemps: 4
		         numLiterals: 4
		         extra: nil.
	prof := Dictionary new
		        at: 'format_version' put: 1;
		        at: 'methods' put: { entry };
		        yourself.
	ir := LLVMAOTProfileCompiler
		      compileProfileDictionary: prof
		      targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT.
	self assert: (ir includesSubstring: '@llvmir_aot_max_bclen = dso_local constant i32 514, align 4').
	parsed := self
		          assertValidPass3ModuleIR: ir
		          target: #x86_64
		          withJit: true
		          address32: false
		          debugInfo: false.
	fn := (parsed at: #functions) at: 'llvmir_aot_fn_m000_M8Cap_m514'.
	self assert: ((fn at: #blocks) includesKey: 'osr_pc_492').
	osrBlkText := String streamContents: [ :s |
		              ((fn at: #blocks) at: 'osr_entry') do: [ :ln | s nextPutAll: ln; lf ] ].
	self assert: (osrBlkText includesSubstring: 'i32 492, label %osr_pc_492')
]

{ #category : 'tests - M7 known sends & pinning' }
LLVMAOTOfflineParityTest >> testM8aBytecodeCap1024Accepts514And1024Rejects1025 [

	| bc1025 entry1025 errMsg |
	self assert: LLVMAOTMethodSpec maxBytecodeLength equals: 1024.
	#( 513 514 1024 ) do: [ :okLen |
		| bc entry spec ir |
		bc := self makeValidNopReturnSelfBytecodesOfLength: okLen.
		entry := self
			         makeEntryNamed: 'M8Cap>>#len' , okLen asString
			         id: 'm000_len' , okLen asString
			         bytecodes: bc
			         numArgs: 0
			         numTemps: 1
			         numLiterals: 4
			         extra: nil.
		spec := LLVMAOTMethodSpec fromProfileRecord: entry.
		LLVMSistaDecoder decodeBytecodes: spec bytecodes.
		ir := LLVMAOTProfileCompiler
			      compileProfileDictionary: (Dictionary new
					       at: 'format_version' put: 1;
					       at: 'methods' put: { entry };
					       yourself)
			      targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT.
		self assert:
			(ir includesSubstring:
				 '@llvmir_aot_max_bclen = dso_local constant i32 ' , okLen asString , ', align 4') ].

	bc1025 := self makeValidNopReturnSelfBytecodesOfLength: 1025.
	entry1025 := self
		             makeEntryNamed: 'M8Cap>>#len1025'
		             id: 'm000_len1025'
		             bytecodes: bc1025
		             numArgs: 0
		             numTemps: 1
		             numLiterals: 4
		             extra: nil.
	errMsg := (self assertSchemaError: [ LLVMAOTMethodSpec fromProfileRecord: entry1025 ]) messageText.
	self assert: errMsg notNil.
	self assert: (errMsg includesSubstring: '1025').

	errMsg := (self assertSchemaError: [
		           LLVMAOTProfileCompiler
			           compileProfileDictionary: (Dictionary new
					            at: 'format_version' put: 1;
					            at: 'methods' put: { entry1025 };
					            yourself)
			           targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT ]) messageText.
	self assert: errMsg notNil.
	self assert: (errMsg includesSubstring: '1025')
]
