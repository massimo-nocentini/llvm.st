"
I am the Smalltalk runtime facade for `pharo-vm`'s embedded LLVM 23 ORC JIT plugin (`LLVMOrcPlugin`).

I expose all 14 named primitives of `LLVMOrcPlugin`, provide a high-level `#compileAndInstall:` pipeline via `LLVMAOTSliceLowering`, offer batch/package/`<llvmAot>` pragma compilation helpers (`#compileAndInstallMethods:`, `#compileAndInstallPackageNamed:`, `#compileAndInstallAllPragmaMethods`), opt-in automatic Tier-3 recompilation (`#autoCompilePragmas`), diagnostic reporting (`#statusReport`, `#topInstalledMethods:`), gracefully report `isAvailable = false` on stock or WebAssembly VMs without the plugin, automatically retire stale compiled methods on `MethodModified`, `MethodRemoved`, `ClassRemoved`, `ClassModifiedClassDefinition`, and `PackageRemoved` via `SystemAnnouncer`, and invalidate stale native handles across image snapshot/restart via `SessionManager`.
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
		'lock',
		'autoCompilePragmas',
		'installsInFlight'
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

{ #category : 'class initialization' }
LLVMOrcEngine class >> unload [
	"Unregister from SessionManager and retire/reset the default engine instance."

	self resetDefault.
	[ SessionManager default unregisterClassNamed: self name ]
		on: Error
		do: [ :ignore | ]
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

{ #category : 'private' }
LLVMOrcEngine >> aotTargetForMethod: aCompiledMethod [
	"Answer #all, #native, or #wasm if aCompiledMethod carries a single valid <llvmAot> or <llvmAot:> pragma, or nil otherwise."

	| matching pragma target |
	(aCompiledMethod notNil and: [ aCompiledMethod isCompiledMethod ]) ifFalse: [ ^ nil ].
	matching := aCompiledMethod pragmas select: [ :p |
		            p selector == #llvmAot or: [ p selector == #llvmAot: ] ].
	matching size = 1 ifFalse: [ ^ nil ].
	pragma := matching first.
	pragma selector == #llvmAot ifTrue: [ ^ #all ].
	pragma arguments isEmpty ifTrue: [ ^ nil ].
	target := pragma arguments first.
	(target isString and: [ #( #all #native #wasm ) includes: target asSymbol ])
		ifTrue: [ ^ target asSymbol ].
	^ nil
]

{ #category : 'accessing' }
LLVMOrcEngine >> autoCompilePragmas [

	^ autoCompilePragmas == true
]

{ #category : 'accessing' }
LLVMOrcEngine >> autoCompilePragmas: aBoolean [

	autoCompilePragmas := aBoolean == true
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
		  installsInFlight := (installsInFlight ifNil: [ 0 ]) + 1.
		  [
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
			  ensure: [ installsInFlight := installsInFlight - 1 ] ]
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstallAllPragmaMethods [
	"Discover all <llvmAot> and <llvmAot: #all|#native> methods in the image and compile/install them at default optLevel 2."

	^ self compileAndInstallAllPragmaMethodsOptLevel: 2
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstallAllPragmaMethodsOptLevel: optLevel [
	"Discover all <llvmAot> and <llvmAot: #all|#native> methods in the image (skipping <llvmAot: #wasm>-only methods) and compile/install them at optLevel."

	| methods |
	methods := OrderedCollection new.
	Smalltalk globals allClassesAndTraits do: [ :classOrTrait |
		{ classOrTrait. classOrTrait classSide } do: [ :behavior |
			behavior localMethods do: [ :method |
				(self isNativeAotPragmaMethod: method) ifTrue: [
					methods add: method ] ] ] ].
	methods := methods sorted: [ :a :b |
		           (self methodSortKeyFor: a) <= (self methodSortKeyFor: b) ].
	^ self compileAndInstallMethods: methods optLevel: optLevel
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstallMethods: aMethodCollection [
	"Compile and install every eligible method in aMethodCollection at default optLevel 2."

	^ self compileAndInstallMethods: aMethodCollection optLevel: 2
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstallMethods: aMethodCollection optLevel: optLevel [
	"Compile and install every eligible method in aMethodCollection, returning a Dictionary with #installed -> OrderedCollection and #skipped -> OrderedCollection of (method -> reason)."

	| installed skipped |
	installed := OrderedCollection new.
	skipped := OrderedCollection new.
	aMethodCollection do: [ :method |
		[ installed add: (self compileAndInstall: method optLevel: optLevel) ]
			on: LLVMOrcUnsupportedMethod , LLVMOrcError
			do: [ :ex |
				| reason |
				reason := (ex messageText ifNil: [ '' ]) ifEmpty: [ ex class name asString ].
				skipped add: method -> reason ] ].
	^ Dictionary new
		  at: #installed put: installed;
		  at: #skipped put: skipped;
		  yourself
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstallPackageNamed: aPackageNameString [
	"Compile and install all eligible methods in the named package at default optLevel 2."

	^ self compileAndInstallPackageNamed: aPackageNameString optLevel: 2
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstallPackageNamed: aPackageNameString optLevel: optLevel [
	"Compile and install all eligible methods in the named package (Pharo 12 RPackageOrganizer and Pharo 14+ PackageOrganizer compatible) at optLevel."

	| pkg methods |
	pkg := self packageNamed: aPackageNameString.
	methods := (pkg methods select: [ :each |
		            each notNil and: [ each isCompiledMethod ] ]) sorted: [ :a :b |
		           (self methodSortKeyFor: a) <= (self methodSortKeyFor: b) ].
	^ self compileAndInstallMethods: methods optLevel: optLevel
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
LLVMOrcEngine >> disableAutoCompilePragmas [

	self autoCompilePragmas: false
]

{ #category : 'controlling' }
LLVMOrcEngine >> enable [

	^ self enable: true
]

{ #category : 'controlling' }
LLVMOrcEngine >> enable: aBoolean [

	^ self primitiveEnable: aBoolean
]

{ #category : 'controlling' }
LLVMOrcEngine >> enableAutoCompilePragmas [

	self autoCompilePragmas: true
]

{ #category : 'system startup' }
LLVMOrcEngine >> handleSessionStartUp [
	"Invalidate all handles, cached plugin availability, and cached VM layout from a previous VM session after image snapshot/restart."

	self lock critical: [
		activeUnits values do: [ :u | u markRetired ].
		installedBySlot values do: [ :m | m markRetired ].
		activeUnits := Dictionary new.
		installedBySlot := Dictionary new.
		installsInFlight := 0.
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
	autoCompilePragmas := false.
	installsInFlight := 0.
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
		at: #MethodAdded
		ifPresent: [ :cls | target when: cls send: #onMethodChanged: to: self ].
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
LLVMOrcEngine >> installedMethodRegistryKeyFor: anInstalledMethod [
	"Return { headerOop. fnv1a64. bcLen } from anInstalledMethod's artifact when present, or compute from its method directly."

	anInstalledMethod artifact ifNotNil: [ :art |
		^ { art headerOop. art fnv1a64. art bytecodeSize } ].
	^ self methodRegistryKeyFor: anInstalledMethod method
]

{ #category : 'accessing' }
LLVMOrcEngine >> installsInFlight [

	^ installsInFlight ifNil: [ 0 ]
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

{ #category : 'private' }
LLVMOrcEngine >> isNativeAotPragmaMethod: aCompiledMethod [
	"Answer whether aCompiledMethod carries <llvmAot>, <llvmAot: #all>, or <llvmAot: #native> (skipping <llvmAot: #wasm>-only methods)."

	| target |
	target := self aotTargetForMethod: aCompiledMethod.
	^ target == #all or: [ target == #native ]
]

{ #category : 'querying' }
LLVMOrcEngine >> lastError [

	^ self primitiveLastError
]

{ #category : 'private' }
LLVMOrcEngine >> lock [

	^ lock ifNil: [ lock := Monitor new ]
]

{ #category : 'private' }
LLVMOrcEngine >> methodRegistryKeyFor: aCompiledMethod [
	"Compute the VM AOT registry key { headerOop. fnv1a64. bcLen } directly from aCompiledMethod, or nil if invalid."

	| headerOop start end bcLen bytecodes fnv1a64 |
	(aCompiledMethod notNil and: [ aCompiledMethod isCompiledMethod ]) ifFalse: [ ^ nil ].
	headerOop := LLVMAOTFrameModel headerOopForMethod: aCompiledMethod.
	start := aCompiledMethod initialPC.
	end := aCompiledMethod endPC.
	bcLen := (end - start + 1) max: 0.
	bytecodes := ByteArray new: bcLen.
	start to: end do: [ :i | bytecodes at: i - start + 1 put: (aCompiledMethod at: i) ].
	fnv1a64 := LLVMAOTRuntimeABI fnv1a64ForHeaderOop: headerOop bytecodes: bytecodes.
	^ { headerOop. fnv1a64. bcLen }
]

{ #category : 'private' }
LLVMOrcEngine >> methodSortKeyFor: aCompiledMethod [

	| clsName |
	clsName := aCompiledMethod methodClass
		           ifNil: [ '' ]
		           ifNotNil: [ :cls | (cls name ifNil: [ '' ]) asString ].
	^ clsName , '>>#' , (aCompiledMethod selector ifNil: [ '' ]) asString
]

{ #category : 'system hooks' }
LLVMOrcEngine >> onClassRemoved: anAnnouncement [

	(self installsInFlight = 0 and: [ installedBySlot isEmpty ]) ifTrue: [ ^ self ].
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

	(self installsInFlight = 0 and: [
		 installedBySlot isEmpty and: [ autoCompilePragmas ~= true ] ]) ifTrue: [ ^ self ].
	self lock critical: [
		| oldMethod newMethod |
		(installedBySlot isEmpty and: [ autoCompilePragmas ~= true ]) ifTrue: [ ^ self ].
		anAnnouncement ifNil: [ ^ self ].
		oldMethod := nil.
		newMethod := nil.
		(anAnnouncement respondsTo: #oldMethod)
			ifTrue: [
				oldMethod := anAnnouncement oldMethod.
				newMethod := (anAnnouncement respondsTo: #newMethod)
					             ifTrue: [ anAnnouncement newMethod ]
					             ifFalse: [
						             (anAnnouncement respondsTo: #method)
							             ifTrue: [ anAnnouncement method ]
							             ifFalse: [ nil ] ] ]
			ifFalse: [
				(anAnnouncement respondsTo: #methodRemoved)
					ifTrue: [ oldMethod := anAnnouncement methodRemoved ]
					ifFalse: [
						(anAnnouncement respondsTo: #methodAdded)
							ifTrue: [ newMethod := anAnnouncement methodAdded ]
							ifFalse: [
								(anAnnouncement respondsTo: #method)
									ifTrue: [ oldMethod := anAnnouncement method ] ] ] ].
		(oldMethod notNil and: [ installedBySlot isEmpty not ]) ifTrue: [
			self retireMethodIfInstalled: oldMethod ].
		(autoCompilePragmas == true and: [
			 self isNativeAotPragmaMethod: newMethod ]) ifTrue: [
			(self isAvailable and: [ self isEnabled ]) ifTrue: [
				[ self compileAndInstall: newMethod ]
					on: Error
					do: [ :ignore | ] ] ] ]
]

{ #category : 'private' }
LLVMOrcEngine >> packageNamed: aPackageNameString [
	"Look up a package by String or Symbol across Pharo 12-13 (RPackageOrganizer) and Pharo 14+ (PackageOrganizer)."

	| org nameStr |
	aPackageNameString isString ifFalse: [
		(aPackageNameString notNil and: [ aPackageNameString respondsTo: #methods ])
			ifTrue: [ ^ aPackageNameString ].
		LLVMOrcError signal: 'Invalid package name: ' , aPackageNameString printString ].
	org := (Smalltalk globals
		        at: #PackageOrganizer
		        ifAbsent: [ Smalltalk globals at: #RPackageOrganizer ifAbsent: [ nil ] ])
		       ifNotNil: [ :cls | cls default ].
	org ifNil: [
		LLVMOrcError signal: 'No PackageOrganizer or RPackageOrganizer available in this image' ].
	nameStr := aPackageNameString asString.
	^ org
		  packageNamed: nameStr
		  ifAbsent: [
			  org
				  packageNamed: nameStr asSymbol
				  ifAbsent: [ LLVMOrcError signal: 'Package not found: ' , nameStr ] ]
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

{ #category : 'private' }
LLVMOrcEngine >> recordOrcError: anLLVMOrcError defaultPrimitive: aPrimitiveName into: errArray [

	(errArray at: 1) ifNotNil: [ ^ self ].
	errArray at: 1 put: (anLLVMOrcError primitiveName ifNil: [ aPrimitiveName ]).
	errArray at: 2 put: anLLVMOrcError errorCode.
	errArray at: 3 put: (anLLVMOrcError pluginMessage ifNil: [ anLLVMOrcError messageText ])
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
		  installsInFlight := (installsInFlight ifNil: [ 0 ]) + 1.
		  [
			  self retireDisplacedMethodsMatchingMethod: aCompiledMethod.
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
			  ensure: [ installsInFlight := installsInFlight - 1 ] ]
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
	"Retire all tracked ORC units and slots, continuing across failures and signaling the first non-already-retired error at the end."

	^ self lock critical: [
		  | retiredCount firstErr units slots |
		  retiredCount := 0.
		  firstErr := { nil. nil. nil }.
		  units := activeUnits values asArray.
		  units do: [ :u |
			  u isValid ifTrue: [
				  [ retiredCount := retiredCount + (self retireCodeUnit: u) ]
					  on: LLVMOrcError
					  do: [ :ex |
						  (self isAlreadyRetiredError: ex) ifFalse: [
							  self
								  recordOrcError: ex
								  defaultPrimitive: 'primitiveRetireUnit'
								  into: firstErr ] ] ] ].
		  slots := installedBySlot values asArray.
		  slots do: [ :im |
			  im isValid ifTrue: [
				  [
					  (self retireInstalledMethod: im) == true ifTrue: [
						  retiredCount := retiredCount + 1 ] ]
					  on: LLVMOrcError
					  do: [ :ex |
						  (self isAlreadyRetiredError: ex) ifFalse: [
							  self
								  recordOrcError: ex
								  defaultPrimitive: 'primitiveRetireSlot'
								  into: firstErr ] ] ] ].
		  self signalDeferredOrcError: firstErr.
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
LLVMOrcEngine >> retireDisplacedMethodsMatchingMethod: aCompiledMethod [
	"Retire any tracked live slots whose (headerOop, fnv1a64, bcLen) key matches aCompiledMethod, even when artifact is nil."

	| targetKey matches |
	targetKey := self methodRegistryKeyFor: aCompiledMethod.
	targetKey ifNil: [ ^ self ].
	matches := (installedBySlot values select: [ :im |
		            im isValid and: [ (self installedMethodRegistryKeyFor: im) = targetKey ] ])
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
		  | retiredAny matches firstErr |
		  retiredAny := false.
		  firstErr := { nil. nil. nil }.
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
								  self
									  recordOrcError: ex
									  defaultPrimitive: 'primitiveRetireSlot'
									  into: firstErr ] ] ] ].
		  self signalDeferredOrcError: firstErr.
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
LLVMOrcEngine >> signalDeferredOrcError: errArray [

	(errArray at: 1) ifNil: [ ^ self ].
	LLVMOrcError
		signalPrimitive: (errArray at: 1)
		errorCode: (errArray at: 2)
		pluginMessage: (errArray at: 3)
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

{ #category : 'diagnostics' }
LLVMOrcEngine >> statusReport [
	"Answer a concise multi-line String summarizing availability, enabled state, host CPU/triple, active units, slot counts, total matches, and top installed methods by hits."

	| info stats top |
	self isAvailable ifFalse: [
		^ String streamContents: [ :s |
			  s
				  nextPutAll: 'LLVMOrcEngine: unavailable (LLVMOrcPlugin not loaded)'; lf;
				  nextPutAll: '  enabled: false'; lf;
				  nextPutAll: '  autoCompilePragmas: '; print: self autoCompilePragmas; lf;
				  nextPutAll: '  activeUnits: '; print: self activeUnits size;
				  nextPutAll: ', trackedSlots: '; print: self installedMethods size ] ].
	info := [ self info ] on: LLVMOrcError do: [ :ignore | nil ].
	stats := [ self registryStats ] on: LLVMOrcError do: [ :ignore | nil ].
	top := self topInstalledMethods: 5.
	^ String streamContents: [ :s |
		  s
			  nextPutAll: 'LLVMOrcEngine: available (';
			  nextPutAll: (info ifNotNil: [ (info at: #llvmVersion ifAbsent: [ '?' ]) asString ] ifNil: [ '?' ]);
			  nextPutAll: ', abi=';
			  print: (info ifNotNil: [ info at: #abiVersion ifAbsent: [ '?' ] ] ifNil: [ '?' ]);
			  nextPut: $); lf;
			  nextPutAll: '  enabled: '; print: (info ifNotNil: [ info at: #enabled ifAbsent: [ false ] ] ifNil: [ false ]);
			  nextPutAll: ', autoCompilePragmas: '; print: self autoCompilePragmas; lf.
		  info ifNotNil: [
			  s
				  nextPutAll: '  host: ';
				  nextPutAll: (info at: #hostCpu ifAbsent: [ '?' ]) asString;
				  nextPutAll: ' (';
				  nextPutAll: (info at: #hostTriple ifAbsent: [ '?' ]) asString;
				  nextPut: $); lf ].
		  stats ifNotNil: [
			  s
				  nextPutAll: '  units: active='; print: (stats at: #activeUnits ifAbsent: [ 0 ]);
				  nextPutAll: ', tracked='; print: self activeUnits size;
				  nextPutAll: ', pendingReclaim='; print: (stats at: #retiredPendingUnits ifAbsent: [ 0 ]);
				  nextPutAll: ', epoch='; print: (stats at: #aotEpoch ifAbsent: [ 0 ]); lf;
				  nextPutAll: '  slots: live='; print: (stats at: #liveCount ifAbsent: [ 0 ]);
				  nextPutAll: ', static='; print: (stats at: #staticCount ifAbsent: [ 0 ]);
				  nextPutAll: ', retired='; print: (stats at: #retiredCount ifAbsent: [ 0 ]);
				  nextPutAll: ', total='; print: (stats at: #totalSlots ifAbsent: [ 0 ]);
				  nextPutAll: ', matches='; print: (stats at: #totalMatches ifAbsent: [ 0 ]); lf ].
		  top isEmpty
			  ifTrue: [ s nextPutAll: '  topInstalledMethods: none' ]
			  ifFalse: [
				  s nextPutAll: '  topInstalledMethods:'; lf.
				  top withIndexDo: [ :im :idx |
					  | hits |
					  hits := [ im hits ] on: LLVMOrcError do: [ :ignore | 0 ].
					  idx > 1 ifTrue: [ s lf ].
					  s
						  nextPutAll: '    ';
						  print: idx;
						  nextPutAll: '. ';
						  nextPutAll: im methodDisplayName;
						  nextPutAll: ' (hits=';
						  print: hits;
						  nextPutAll: ', slot=';
						  print: im slotHandle;
						  nextPut: $) ] ] ]
]

{ #category : 'diagnostics' }
LLVMOrcEngine >> topInstalledMethods: limitInteger [
	"Answer up to limitInteger live installed methods sorted by descending execution hit count."

	| valid pairs sorted count |
	(limitInteger isNil or: [ limitInteger <= 0 ]) ifTrue: [ ^ #(  ) ].
	valid := self installedMethods.
	valid isEmpty ifTrue: [ ^ #(  ) ].
	pairs := valid collect: [ :im |
		         | hits |
		         hits := self isAvailable
			                 ifTrue: [ [ im hits ] on: LLVMOrcError do: [ :ignore | 0 ] ]
			                 ifFalse: [ 0 ].
		         im -> hits ].
	sorted := pairs asArray sorted: [ :a :b |
		          a value = b value
			          ifTrue: [ a key slotHandle <= b key slotHandle ]
			          ifFalse: [ a value > b value ] ].
	count := limitInteger min: sorted size.
	^ (sorted copyFrom: 1 to: count) collect: #key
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
		  layout validateStrictLiveLayout.
		  cachedLayout := layout.
		  cachedLayoutSession := Smalltalk session.
		  cachedLayout ]
]
