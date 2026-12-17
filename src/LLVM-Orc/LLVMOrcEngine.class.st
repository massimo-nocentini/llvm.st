"
I am the Smalltalk runtime facade for `pharo-vm`'s embedded LLVM 23 ORC JIT plugin (`LLVMOrcPlugin`).

I expose all 14 named primitives of `LLVMOrcPlugin`, provide a high-level `#compileAndInstall:` pipeline via `LLVMAOTSliceLowering`, gracefully report `isAvailable = false` on stock or WebAssembly VMs without the plugin, automatically retire stale compiled methods on `MethodModified`, `MethodRemoved`, `ClassRemoved`, `ClassModifiedClassDefinition`, and `PackageRemoved` via `SystemAnnouncer`, and invalidate stale native handles across image snapshot/restart via `SessionManager`.
"
Class {
	#name : 'LLVMOrcEngine',
	#superclass : 'Object',
	#instVars : [
		'cachedLayout',
		'cachedLayoutSession',
		'cachedAvailable',
		'cachedSession',
		'activeUnits',
		'installedBySlot',
		'hooksInstalled',
		'lock'
	],
	#classVars : [
		'Default'
	],
	#category : 'LLVM-Orc',
	#package : 'LLVM-Orc'
}

{ #category : 'accessing' }
LLVMOrcEngine class >> default [

	^ Default ifNil: [ Default := self new ]
]

{ #category : 'class initialization' }
LLVMOrcEngine class >> initialize [

	SessionManager default registerSystemClassNamed: self name
]

{ #category : 'testing' }
LLVMOrcEngine class >> isAvailable [

	^ self default isAvailable
]

{ #category : 'accessing' }
LLVMOrcEngine class >> resetDefault [

	Default ifNotNil: [ :eng |
		[ eng retireAll ] on: Error do: [ :ignore | ].
		eng uninstallSystemHooks ].
	Default := nil
]

{ #category : 'system startup' }
LLVMOrcEngine class >> startUp: resuming [

	resuming ifTrue: [
		Default ifNotNil: [ :eng | eng startUp: resuming ] ]
]

{ #category : 'accessing' }
LLVMOrcEngine >> activeUnits [

	^ self lock critical: [ activeUnits values select: [ :u | u isValid ] ]
]

{ #category : 'private' }
LLVMOrcEngine >> addBehaviorAndClassSide: aBehaviorOrNil to: anIdentitySet [

	aBehaviorOrNil ifNil: [ ^ self ].
	anIdentitySet add: aBehaviorOrNil.
	(aBehaviorOrNil respondsTo: #instanceSide) ifTrue: [
		aBehaviorOrNil instanceSide ifNotNil: [ :inst | anIdentitySet add: inst ] ].
	(aBehaviorOrNil respondsTo: #classSide) ifTrue: [
		aBehaviorOrNil classSide ifNotNil: [ :cls | anIdentitySet add: cls ] ]
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstall: aCompiledMethod [

	^ self compileAndInstall: aCompiledMethod optLevel: 2
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstall: aCompiledMethod optLevel: optLevel [

	^ self
		  compileAndInstall: aCompiledMethod
		  optLevel: optLevel
		  forceBailSupport: false
		  forceBailAtPC: nil
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstall: aCompiledMethod optLevel: optLevel forceBailAtPC: aPcOrNil [

	^ self
		  compileAndInstall: aCompiledMethod
		  optLevel: optLevel
		  forceBailSupport: false
		  forceBailAtPC: aPcOrNil
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstall: aCompiledMethod optLevel: optLevel forceBailSupport: aBoolean [

	^ self
		  compileAndInstall: aCompiledMethod
		  optLevel: optLevel
		  forceBailSupport: aBoolean
		  forceBailAtPC: nil
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstall: aCompiledMethod optLevel: optLevel forceBailSupport: aBoolean forceBailAtPC: aPcOrNil [
	"Lower aCompiledMethod to LLVM IR using the live VM layout, compile via LLVMOrcPlugin, and register entry 0."

	^ self lock critical: [
		  | lowering artifact unit installed |
		  lowering := LLVMAOTSliceLowering new
			              targetLayout: self vmLayout;
			              forceBailSupport: aBoolean;
			              forceBailAtPC: aPcOrNil;
			              yourself.
		  artifact := lowering lowerMethod: aCompiledMethod.
		  unit := self
			          compileIR: artifact irString
			          name: artifact functionName
			          optLevel: optLevel.
		  [
			  self retireMethod: aCompiledMethod.
			  installed := self
				               registerUnit: unit
				               entry: 0
				               method: aCompiledMethod
				               flags: artifact flags
				               artifact: artifact ]
			  on: Error
			  do: [ :ex |
				  [ self retireCodeUnit: unit ] on: Error do: [ :ignore | ].
				  ex pass ].
		  installed ]
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileBitcode: aByteArray name: aNameString optLevel: optLevel [

	^ self lock critical: [
		  | handle unit |
		  handle := self
			            primitiveCompileBitcode: aByteArray
			            name: aNameString
			            opt: optLevel.
		  unit := LLVMOrcCodeUnit
			          engine: self
			          handle: handle
			          name: aNameString
			          optLevel: optLevel.
		  activeUnits at: handle put: unit.
		  unit ]
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileIR: anIRString name: aNameString optLevel: optLevel [

	^ self lock critical: [
		  | handle unit |
		  handle := self
			            primitiveCompile: anIRString
			            name: aNameString
			            opt: optLevel.
		  unit := LLVMOrcCodeUnit
			          engine: self
			          handle: handle
			          name: aNameString
			          optLevel: optLevel.
		  activeUnits at: handle put: unit.
		  unit ]
]

{ #category : 'controlling' }
LLVMOrcEngine >> disable [

	^ self enable: false
]

{ #category : 'controlling' }
LLVMOrcEngine >> enable [

	^ self enable: true
]

{ #category : 'controlling' }
LLVMOrcEngine >> enable: aBoolean [

	^ self primitiveEnable: aBoolean
]

{ #category : 'system hooks' }
LLVMOrcEngine >> handleMethodModified: anAnnouncement [

	^ self onMethodChanged: anAnnouncement
]

{ #category : 'system hooks' }
LLVMOrcEngine >> handleMethodRemoved: anAnnouncement [

	^ self onMethodChanged: anAnnouncement
]

{ #category : 'system startup' }
LLVMOrcEngine >> handleSessionStartUp [
	"Invalidate all handles, cached plugin availability, and cached VM layout from a previous VM session after image snapshot/restart."

	self lock critical: [
		activeUnits values do: [ :u | u markRetired ].
		installedBySlot values do: [ :m | m markRetired ].
		activeUnits := Dictionary new.
		installedBySlot := Dictionary new.
		cachedLayout := nil.
		cachedLayoutSession := nil.
		cachedAvailable := nil.
		cachedSession := nil ].
	self installSystemHooks
]

{ #category : 'querying' }
LLVMOrcEngine >> info [

	| arr |
	arr := self primitiveInfo.
	arr ifNil: [
		LLVMOrcError
			signalPrimitive: 'primitiveInfo'
			errorCode: nil
			pluginMessage: 'LLVMOrcPlugin is not available in this VM' ].
	^ Dictionary new
		  at: #abiVersion put: (arr at: 1);
		  at: #llvmVersion put: (arr at: 2);
		  at: #hostTriple put: (arr at: 3);
		  at: #hostCpu put: (arr at: 4);
		  at: #hostFeatures put: (arr at: 5);
		  at: #enabled put: (arr at: 6);
		  yourself
]

{ #category : 'initialization' }
LLVMOrcEngine >> initialize [

	super initialize.
	lock := Monitor new.
	activeUnits := Dictionary new.
	installedBySlot := Dictionary new.
	hooksInstalled := false.
	self installSystemHooks
]

{ #category : 'system hooks' }
LLVMOrcEngine >> installSystemHooks [

	| announcer target |
	hooksInstalled == true ifTrue: [ ^ self ].
	announcer := SystemAnnouncer uniqueInstance.
	target := (announcer respondsTo: #weak)
		          ifTrue: [ announcer weak ]
		          ifFalse: [ announcer ].
	Smalltalk globals
		at: #MethodModified
		ifPresent: [ :cls | target when: cls send: #onMethodChanged: to: self ].
	Smalltalk globals
		at: #MethodRemoved
		ifPresent: [ :cls | target when: cls send: #onMethodChanged: to: self ].
	Smalltalk globals
		at: #ClassRemoved
		ifPresent: [ :cls | target when: cls send: #onClassRemoved: to: self ].
	Smalltalk globals
		at: #ClassModifiedClassDefinition
		ifPresent: [ :cls | target when: cls send: #onClassRemoved: to: self ].
	Smalltalk globals
		at: #PackageRemoved
		ifPresent: [ :cls | target when: cls send: #onClassRemoved: to: self ].
	hooksInstalled := true
]

{ #category : 'accessing' }
LLVMOrcEngine >> installedMethods [

	^ self lock critical: [ installedBySlot values select: [ :m | m isValid ] ]
]

{ #category : 'private' }
LLVMOrcEngine >> isAlreadyRetiredError: anLLVMOrcError [

	| msg |
	msg := (anLLVMOrcError pluginMessage ifNil: [ anLLVMOrcError messageText ])
		       ifNil: [ '' ].
	^ msg includesSubstring: 'already retired'
]

{ #category : 'testing' }
LLVMOrcEngine >> isAvailable [

	| currentSession raw |
	currentSession := Smalltalk session.
	(cachedAvailable notNil and: [ cachedSession == currentSession ]) ifTrue: [
		^ cachedAvailable ].
	raw := self primitiveInfo.
	cachedAvailable := raw isArray and: [ raw size >= 6 ].
	cachedSession := currentSession.
	^ cachedAvailable
]

{ #category : 'testing' }
LLVMOrcEngine >> isEnabled [

	self isAvailable ifFalse: [ ^ false ].
	^ self info at: #enabled
]

{ #category : 'querying' }
LLVMOrcEngine >> lastError [

	^ self primitiveLastError
]

{ #category : 'private' }
LLVMOrcEngine >> lock [

	^ lock ifNil: [ lock := Monitor new ]
]

{ #category : 'system hooks' }
LLVMOrcEngine >> onClassRemoved: anAnnouncement [

	installedBySlot isEmpty ifTrue: [ ^ self ].
	self lock critical: [
		| affectedBehaviors pkg matches |
		installedBySlot isEmpty ifTrue: [ ^ self ].
		self isAvailable ifFalse: [ ^ self ].
		anAnnouncement ifNil: [ ^ self ].
		affectedBehaviors := IdentitySet new.
		pkg := nil.
		(anAnnouncement respondsTo: #classRemoved) ifTrue: [
			self addBehaviorAndClassSide: anAnnouncement classRemoved to: affectedBehaviors ].
		(anAnnouncement respondsTo: #classAffected) ifTrue: [
			self addBehaviorAndClassSide: anAnnouncement classAffected to: affectedBehaviors ].
		(anAnnouncement respondsTo: #oldClassDefinition) ifTrue: [
			self addBehaviorAndClassSide: anAnnouncement oldClassDefinition to: affectedBehaviors ].
		(anAnnouncement respondsTo: #newClassDefinition) ifTrue: [
			self addBehaviorAndClassSide: anAnnouncement newClassDefinition to: affectedBehaviors ].
		(anAnnouncement respondsTo: #package) ifTrue: [
			pkg := anAnnouncement package.
			(pkg notNil and: [ pkg respondsTo: #definedClasses ]) ifTrue: [
				pkg definedClasses do: [ :each |
					self addBehaviorAndClassSide: each to: affectedBehaviors ] ] ].
		matches := (installedBySlot values select: [ :im |
			            im isValid and: [
				            (affectedBehaviors includes: im methodClass)
					            or: [
						            (im method notNil and: [
							             affectedBehaviors includes: im method methodClass ])
							            or: [
								            pkg notNil and: [
									            im method notNil and: [
										            (im method respondsTo: #package) and: [
											            im method package == pkg ] ] ] ] ] ] ]) asArray.
		matches do: [ :im |
			im isValid ifTrue: [
				[ self retireInstalledMethod: im ]
					on: LLVMOrcError
					do: [ :ignore | ] ] ] ]
]

{ #category : 'system hooks' }
LLVMOrcEngine >> onMethodChanged: anAnnouncement [

	installedBySlot isEmpty ifTrue: [ ^ self ].
	self lock critical: [
		| targetMethod |
		installedBySlot isEmpty ifTrue: [ ^ self ].
		anAnnouncement ifNil: [ ^ self ].
		targetMethod := (anAnnouncement respondsTo: #oldMethod)
			                ifTrue: [ anAnnouncement oldMethod ]
			                ifFalse: [
				                (anAnnouncement respondsTo: #methodRemoved)
					                ifTrue: [ anAnnouncement methodRemoved ]
					                ifFalse: [
						                (anAnnouncement respondsTo: #method)
							                ifTrue: [ anAnnouncement method ]
							                ifFalse: [ nil ] ] ].
		targetMethod ifNotNil: [ self retireMethodIfInstalled: targetMethod ] ]
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveCompile: irString name: nameString opt: optLevel [

	<primitive: 'primitiveCompile' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveCompile' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveCompileBitcode: aByteArray name: nameString opt: optLevel [

	<primitive: 'primitiveCompileBitcode' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveCompileBitcode' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveEnable: aBoolean [

	<primitive: 'primitiveEnable' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveEnable' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveInfo [

	<primitive: 'primitiveInfo' module: 'LLVMOrcPlugin' error: ec>
	^ nil
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveLastError [

	<primitive: 'primitiveLastError' module: 'LLVMOrcPlugin' error: ec>
	^ ''
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveReclaim [

	<primitive: 'primitiveReclaim' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveReclaim' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveRegister: unitHandle entry: zeroBasedIdx method: aCompiledMethod flags: flagsInt [

	<primitive: 'primitiveRegister' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveRegister' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveRegistryStats [

	<primitive: 'primitiveRegistryStats' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveRegistryStats' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveRetireSlot: slotHandle [

	<primitive: 'primitiveRetireSlot' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveRetireSlot' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveRetireUnit: unitHandle [

	<primitive: 'primitiveRetireUnit' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveRetireUnit' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveSetOption: keyString value: intOrBool [

	<primitive: 'primitiveSetOption' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveSetOption' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveSlotFor: aCompiledMethod [

	<primitive: 'primitiveSlotFor' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveSlotFor' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveSlotStats: slotHandleOrRawIndex [

	<primitive: 'primitiveSlotStats' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveSlotStats' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveVMLayout [

	<primitive: 'primitiveVMLayout' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveVMLayout' errorCode: ec
]

{ #category : 'lifecycle' }
LLVMOrcEngine >> reclaim [

	^ self primitiveReclaim
]

{ #category : 'registration' }
LLVMOrcEngine >> registerUnit: aCodeUnit entry: zeroBasedIdx method: aCompiledMethod flags: flagsInt [

	^ self
		  registerUnit: aCodeUnit
		  entry: zeroBasedIdx
		  method: aCompiledMethod
		  flags: flagsInt
		  artifact: nil
]

{ #category : 'registration' }
LLVMOrcEngine >> registerUnit: aCodeUnit entry: zeroBasedIdx method: aCompiledMethod flags: flagsInt artifact: anArtifactOrNil [

	^ self lock critical: [
		  | slotHandle installed |
		  anArtifactOrNil ifNotNil: [
			  self retireDisplacedMethodsMatchingArtifact: anArtifactOrNil ].
		  slotHandle := self
			                primitiveRegister: aCodeUnit handle
			                entry: zeroBasedIdx
			                method: aCompiledMethod
			                flags: flagsInt.
		  installed := LLVMOrcInstalledMethod
			               engine: self
			               unit: aCodeUnit
			               slotHandle: slotHandle
			               method: aCompiledMethod
			               entryIndex: zeroBasedIdx
			               flags: flagsInt
			               artifact: anArtifactOrNil.
		  aCodeUnit addInstalledMethod: installed.
		  installedBySlot at: slotHandle put: installed.
		  installed ]
]

{ #category : 'querying' }
LLVMOrcEngine >> registryStats [

	| arr |
	arr := self primitiveRegistryStats.
	^ Dictionary new
		  at: #staticCount put: (arr at: 1);
		  at: #liveCount put: (arr at: 2);
		  at: #retiredCount put: (arr at: 3);
		  at: #totalSlots put: (arr at: 4);
		  at: #htabSize put: (arr at: 5);
		  at: #maxBcLen put: (arr at: 6);
		  at: #aotEpoch put: (arr at: 7);
		  at: #totalMatches put: (arr at: 8);
		  at: #activeUnits put: (arr at: 9);
		  at: #retiredPendingUnits put: (arr at: 10);
		  yourself
]

{ #category : 'lifecycle' }
LLVMOrcEngine >> retireAll [

	^ self lock critical: [
		  | retiredCount units slots |
		  retiredCount := 0.
		  units := activeUnits values asArray.
		  units do: [ :u |
			  u isValid ifTrue: [
				  [ retiredCount := retiredCount + (self retireCodeUnit: u) ]
					  on: LLVMOrcError
					  do: [ :ex |
						  (self isAlreadyRetiredError: ex) ifFalse: [ ex pass ] ] ] ].
		  slots := installedBySlot values asArray.
		  slots do: [ :im |
			  im isValid ifTrue: [
				  [ self retireInstalledMethod: im ]
					  on: LLVMOrcError
					  do: [ :ex |
						  (self isAlreadyRetiredError: ex) ifFalse: [ ex pass ] ] ] ].
		  retiredCount ]
]

{ #category : 'lifecycle' }
LLVMOrcEngine >> retireCodeUnit: aCodeUnit [

	^ self lock critical: [
		  | count |
		  aCodeUnit isValid ifFalse: [ ^ 0 ].
		  count := 0.
		  [ count := self primitiveRetireUnit: aCodeUnit handle ]
			  ensure: [
				  aCodeUnit markRetired.
				  activeUnits removeKey: aCodeUnit handle ifAbsent: [ ].
				  aCodeUnit installedMethods do: [ :m |
					  installedBySlot removeKey: m slotHandle ifAbsent: [ ] ] ].
		  count ]
]

{ #category : 'private' }
LLVMOrcEngine >> retireDisplacedMethodsMatchingArtifact: anArtifact [

	| matches |
	matches := (installedBySlot values select: [ :im |
		            im isValid and: [
			            im artifact notNil and: [
				            im artifact headerOop = anArtifact headerOop and: [
					            im artifact fnv1a64 = anArtifact fnv1a64 and: [
						            im artifact bytecodeSize = anArtifact bytecodeSize ] ] ] ] ])
		           asArray.
	matches do: [ :im |
		im isValid ifTrue: [
			[ self retireInstalledMethod: im ]
				on: LLVMOrcError
				do: [ :ignore | ] ] ]
]

{ #category : 'lifecycle' }
LLVMOrcEngine >> retireInstalledMethod: anInstalledMethod [

	^ self lock critical: [
		  | res unit |
		  anInstalledMethod isValid ifFalse: [ ^ false ].
		  unit := anInstalledMethod unit.
		  res := false.
		  [
			  res := [ self primitiveRetireSlot: anInstalledMethod slotHandle ]
				         on: LLVMOrcError
				         do: [ :ex |
					         (self isAlreadyRetiredError: ex)
						         ifTrue: [ false ]
						         ifFalse: [ ex pass ] ] ]
			  ensure: [
				  anInstalledMethod markRetired.
				  installedBySlot removeKey: anInstalledMethod slotHandle ifAbsent: [ ].
				  self retireUnitIfNoValidMethods: unit ].
		  res ]
]

{ #category : 'lifecycle' }
LLVMOrcEngine >> retireMethod: aCompiledMethod [
	"Retire any tracked ORC slot(s) currently installed for aCompiledMethod. Returns true if any slot was retired."

	^ self lock critical: [
		  | retiredAny matches firstErrPrim firstErrCode firstErrMsg |
		  retiredAny := false.
		  firstErrPrim := nil.
		  matches := (installedBySlot values select: [ :im |
			              im isValid and: [ im method == aCompiledMethod ] ]) asArray.
		  matches do: [ :im |
			  im isValid ifTrue: [
				  [
					  self retireInstalledMethod: im.
					  retiredAny := true ]
					  on: LLVMOrcError
					  do: [ :ex |
						  (self isAlreadyRetiredError: ex)
							  ifTrue: [ retiredAny := true ]
							  ifFalse: [
								  firstErrPrim ifNil: [
									  firstErrPrim := ex primitiveName ifNil: [ 'primitiveRetireSlot' ].
									  firstErrCode := ex errorCode.
									  firstErrMsg := ex pluginMessage ifNil: [ ex messageText ] ] ] ] ] ].
		  firstErrPrim ifNotNil: [
			  LLVMOrcError
				  signalPrimitive: firstErrPrim
				  errorCode: firstErrCode
				  pluginMessage: firstErrMsg ].
		  retiredAny ]
]

{ #category : 'private' }
LLVMOrcEngine >> retireMethodIfInstalled: aCompiledMethod [

	self isAvailable ifFalse: [ ^ self ].
	[ self retireMethod: aCompiledMethod ]
		on: LLVMOrcError
		do: [ :ignore | ]
]

{ #category : 'lifecycle' }
LLVMOrcEngine >> retireSlot: slotHandle [

	^ self lock critical: [
		  | res |
		  [ res := self primitiveRetireSlot: slotHandle ]
			  ensure: [
				  (installedBySlot removeKey: slotHandle ifAbsent: [ nil ]) ifNotNil: [ :im |
					  im markRetired.
					  self retireUnitIfNoValidMethods: im unit ] ].
		  res ]
]

{ #category : 'lifecycle' }
LLVMOrcEngine >> retireUnit: unitHandle [

	^ self lock critical: [
		  | count |
		  [ count := self primitiveRetireUnit: unitHandle ]
			  ensure: [
				  (activeUnits removeKey: unitHandle ifAbsent: [ nil ]) ifNotNil: [ :u |
					  u markRetired.
					  u installedMethods do: [ :im |
						  installedBySlot removeKey: im slotHandle ifAbsent: [ ] ] ] ].
		  count ]
]

{ #category : 'private' }
LLVMOrcEngine >> retireUnitIfNoValidMethods: aCodeUnitOrNil [

	(aCodeUnitOrNil notNil and: [
		 aCodeUnitOrNil isValid and: [
			 aCodeUnitOrNil installedMethods noneSatisfy: [ :each | each isValid ] ] ]) ifTrue: [
		[ self retireCodeUnit: aCodeUnitOrNil ]
			on: LLVMOrcError
			do: [ :ignore | ] ]
]

{ #category : 'controlling' }
LLVMOrcEngine >> setOption: keyString value: intOrBool [

	^ self primitiveSetOption: keyString value: intOrBool
]

{ #category : 'private' }
LLVMOrcEngine >> signalPrimitiveFailure: aPrimitiveName errorCode: ec [

	LLVMOrcError
		signalPrimitive: aPrimitiveName
		errorCode: ec
		pluginMessage: self lastError
]

{ #category : 'querying' }
LLVMOrcEngine >> slotFor: aCompiledMethod [

	^ self primitiveSlotFor: aCompiledMethod
]

{ #category : 'querying' }
LLVMOrcEngine >> slotStats: slotHandleOrRawIndex [

	| arr |
	arr := self primitiveSlotStats: slotHandleOrRawIndex.
	^ Dictionary new
		  at: #state put: (arr at: 1);
		  at: #unitId put: (arr at: 2);
		  at: #flags put: (arr at: 3);
		  at: #bcLen put: (arr at: 4);
		  at: #hits put: (arr at: 5);
		  at: #hashHex put: (arr at: 6);
		  at: #headerHex put: (arr at: 7);
		  yourself
]

{ #category : 'system startup' }
LLVMOrcEngine >> startUp: resuming [

	resuming ifTrue: [ self handleSessionStartUp ]
]

{ #category : 'system hooks' }
LLVMOrcEngine >> uninstallSystemHooks [

	SystemAnnouncer uniqueInstance unsubscribe: self.
	hooksInstalled := false
]

{ #category : 'querying' }
LLVMOrcEngine >> vmLayout [

	^ self lock critical: [
		  | layout |
		  (cachedLayout notNil and: [ cachedLayoutSession == Smalltalk session ]) ifTrue: [
			  ^ cachedLayout ].
		  layout := LLVMTargetLayout fromPrimitiveResult: self primitiveVMLayout.
		  layout validateLiveLayout.
		  cachedLayout := layout.
		  cachedLayoutSession := Smalltalk session.
		  cachedLayout ]
]
