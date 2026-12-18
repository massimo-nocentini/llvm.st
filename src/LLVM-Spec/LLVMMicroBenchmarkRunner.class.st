"
I run repeatable Pass 2 JIT vs Live Tier-3 ORC A/B micro-benchmarks for a target `CompiledMethod` and workload block, verifying bit-exact result parity, measuring live ORC hit delta (warning when the workload never exercises the target method), and cleanly restoring both `LLVMOrcEngine>>isEnabled` and the target method's prior live ORC slot state.
When `LLVMOrcPlugin` is unavailable (stock Pharo or WebAssembly), I still run the baseline timing and report `orcAvailable = false` cleanly.
"
Class {
	#name : 'LLVMMicroBenchmarkRunner',
	#superclass : 'Object',
	#instVars : [
		'engine',
		'targetMethod',
		'workloadBlock',
		'iterations',
		'warmupIterations',
		'optLevel',
		'restorePreviousState'
	],
	#category : 'LLVM-Spec-Model',
	#package : 'LLVM-Spec',
	#tag : 'Model'
}

{ #category : 'instance creation' }
LLVMMicroBenchmarkRunner class >> engine: anLLVMOrcEngine targetMethod: aCompiledMethod workload: aZeroArgBlock iterations: anInteger [

	^ self new
		  engine: anLLVMOrcEngine;
		  targetMethod: aCompiledMethod;
		  workloadBlock: aZeroArgBlock;
		  iterations: anInteger;
		  yourself
]

{ #category : 'accessing' }
LLVMMicroBenchmarkRunner >> engine [

	^ engine ifNil: [ engine := LLVMOrcEngine default ]
]

{ #category : 'accessing' }
LLVMMicroBenchmarkRunner >> engine: anLLVMOrcEngine [

	engine := anLLVMOrcEngine
]

{ #category : 'initialization' }
LLVMMicroBenchmarkRunner >> initialize [

	super initialize.
	iterations := 50000.
	warmupIterations := 2000.
	optLevel := 3.
	restorePreviousState := true
]

{ #category : 'accessing' }
LLVMMicroBenchmarkRunner >> iterations [

	^ iterations
]

{ #category : 'accessing' }
LLVMMicroBenchmarkRunner >> iterations: anInteger [

	iterations := (anInteger ifNil: [ 1 ]) max: 1
]

{ #category : 'private' }
LLVMMicroBenchmarkRunner >> liveInstalledMethodForTarget [

	(targetMethod notNil and: [ targetMethod isCompiledMethod ]) ifFalse: [ ^ nil ].
	^ self engine installedMethods
		  detect: [ :each | each method == targetMethod and: [ each isValid ] ]
		  ifNone: [ nil ]
]

{ #category : 'accessing' }
LLVMMicroBenchmarkRunner >> optLevel [

	^ optLevel
]

{ #category : 'accessing' }
LLVMMicroBenchmarkRunner >> optLevel: anInteger [

	optLevel := ((anInteger ifNil: [ 3 ]) max: 0) min: 3
]

{ #category : 'accessing' }
LLVMMicroBenchmarkRunner >> restorePreviousState [

	^ restorePreviousState
]

{ #category : 'accessing' }
LLVMMicroBenchmarkRunner >> restorePreviousState: aBoolean [

	restorePreviousState := aBoolean == true
]

{ #category : 'running' }
LLVMMicroBenchmarkRunner >> run [
	"Execute Pass 2 baseline and (when available) Live ORC A/B timings, returning a Dictionary with #pass2Ms, #orcMs, #speedup, #deltaPercent, #pass2Result, #orcResult, #resultsMatch, #orcAvailable, #orcHits, #iterations, and #note."

	| orcAvailable wasEnabled wasLiveInstalled phaseBInstalled phaseBSucceeded
	  pass2 pairPass2 orcMs orcResult orcHits note restoreError speedup delta |
	workloadBlock ifNil: [
		self error: 'LLVMMicroBenchmarkRunner requires a workloadBlock.' ].
	orcAvailable := self engine isAvailable.
	wasEnabled := orcAvailable and: [ self engine isEnabled ].
	wasLiveInstalled := orcAvailable and: [ self liveInstalledMethodForTarget notNil ].
	phaseBInstalled := nil.
	phaseBSucceeded := false.
	restoreError := nil.

	[
	"Phase A: Baseline (Pass 2 / interpreter with live ORC slot retired if any)"
	(targetMethod notNil and: [ orcAvailable ]) ifTrue: [
		self engine retireMethodIfInstalled: targetMethod ].
	pairPass2 := self timeWorkload.
	pass2 := pairPass2 first.

	"Phase B: Live Tier-3 ORC (if plugin available and target method provided)"
	orcMs := nil.
	orcResult := nil.
	orcHits := nil.
	note := 'OK'.
	orcAvailable
		ifFalse: [ note := 'LLVMOrcPlugin unavailable on this VM (baseline Pass 1/2 timing only).' ]
		ifTrue: [
			targetMethod
				ifNil: [ note := 'No target CompiledMethod selected for ORC promotion.' ]
				ifNotNil: [
					[
					| pairOrc hitsBefore hitsAfter |
					wasEnabled ifFalse: [ self engine enable ].
					phaseBInstalled := self engine compileAndInstall: targetMethod optLevel: optLevel.
					phaseBSucceeded := true.
					hitsBefore := [ phaseBInstalled hits ] on: Error do: [ 0 ].
					pairOrc := self timeWorkload.
					hitsAfter := [ phaseBInstalled hits ] on: Error do: [ 0 ].
					orcMs := pairOrc first.
					orcResult := pairOrc second.
					orcHits := (hitsAfter - hitsBefore) max: 0.
					orcHits = 0 ifTrue: [
						note := 'Warning: target recorded 0 ORC hits (verify workload dispatches to '
						        , (self engine methodDisplayNameFor: targetMethod) , ').' ] ]
						on: Error
						do: [ :ex | note := 'ORC compile failed: ' , ex messageText ] ] ] ] ensure: [
		(restorePreviousState and: [ orcAvailable ]) ifTrue: [
			targetMethod ifNotNil: [
				wasLiveInstalled
					ifTrue: [
						phaseBSucceeded ifFalse: [
							[ self engine compileAndInstall: targetMethod optLevel: optLevel ]
								on: Error
								do: [ :ex | restoreError := ex messageText ] ] ]
					ifFalse: [
						[ self engine retireMethodIfInstalled: targetMethod ]
							on: Error
							do: [ :ex | restoreError := ex messageText ] ] ].
			wasEnabled ifFalse: [
				[ self engine disable ]
					on: Error
					do: [ :ex | restoreError ifNil: [ restoreError := ex messageText ] ] ] ] ].

	restoreError ifNotNil: [
		note := note , ' [Restore warning: ' , restoreError , ']' ].
	speedup := (orcMs notNil and: [ orcMs > 0.0 ])
		           ifTrue: [ pass2 / orcMs ]
		           ifFalse: [ nil ].
	delta := (orcMs notNil and: [ pass2 > 0.0 ])
		         ifTrue: [ ((orcMs - pass2) / pass2) * 100.0 ]
		         ifFalse: [ nil ].

	^ Dictionary new
		  at: #targetMethod put: targetMethod;
		  at: #iterations put: iterations;
		  at: #optLevel put: optLevel;
		  at: #orcAvailable put: orcAvailable;
		  at: #pass2Ms put: pass2;
		  at: #pass2NsPerIter put: (pass2 * 1000000.0) / iterations asFloat;
		  at: #pass2Result put: pairPass2 second;
		  at: #orcMs put: orcMs;
		  at: #orcNsPerIter put: (orcMs ifNotNil: [ :ms | (ms * 1000000.0) / iterations asFloat ]);
		  at: #orcResult put: orcResult;
		  at: #orcHits put: orcHits;
		  at: #resultsMatch put: (orcMs isNil or: [ pairPass2 second = orcResult ]);
		  at: #speedup put: speedup;
		  at: #deltaPercent put: delta;
		  at: #note put: note;
		  yourself
]

{ #category : 'accessing' }
LLVMMicroBenchmarkRunner >> targetMethod [

	^ targetMethod
]

{ #category : 'accessing' }
LLVMMicroBenchmarkRunner >> targetMethod: aCompiledMethod [

	targetMethod := aCompiledMethod
]

{ #category : 'private' }
LLVMMicroBenchmarkRunner >> timeWorkload [

	| lastValue t0 elapsedUs |
	warmupIterations timesRepeat: [ lastValue := workloadBlock value ].
	t0 := Time microsecondClockValue.
	iterations timesRepeat: [ lastValue := workloadBlock value ].
	elapsedUs := (Time microsecondClockValue - t0) max: 1.
	^ { (elapsedUs / 1000.0). lastValue }
]

{ #category : 'accessing' }
LLVMMicroBenchmarkRunner >> warmupIterations [

	^ warmupIterations
]

{ #category : 'accessing' }
LLVMMicroBenchmarkRunner >> warmupIterations: anInteger [

	warmupIterations := (anInteger ifNil: [ 0 ]) max: 0
]

{ #category : 'accessing' }
LLVMMicroBenchmarkRunner >> workloadBlock [

	^ workloadBlock
]

{ #category : 'accessing' }
LLVMMicroBenchmarkRunner >> workloadBlock: aZeroArgBlock [

	workloadBlock := aZeroArgBlock
]
