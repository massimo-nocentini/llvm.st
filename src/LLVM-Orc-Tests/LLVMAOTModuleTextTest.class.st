"
I verify the small tools that read and rewrite printed LLVM IR lines when one module is merged into another one.
"
Class {
	#name : 'LLVMAOTModuleTextTest',
	#superclass : 'TestCase',
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'tests' }
LLVMAOTModuleTextTest >> testSymbolNameInLine [

	{
		('@llvmir_aot_ksel = external global [16 x i64], align 8' -> 'llvmir_aot_ksel').
		('declare i32 @llvmir_rt_aot_events(ptr, i32) cold' -> 'llvmir_rt_aot_events').
		('declare double @llvm.sqrt.f64(double)' -> 'llvm.sqrt.f64').
		('declare void @foo-bar$1(ptr)' -> 'foo-bar$1').
		('declare void @"foo bar:"(ptr)' -> 'foo bar:').
		('target triple = "wasm64"' -> nil) } do: [ :each |
		self assert: (LLVMModule symbolNameInLine: each key) equals: each value ]
]
