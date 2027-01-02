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

{ #category : 'tests' }
LLVMAOTModuleTextTest >> testRemapMetadataReferences [
	"Every !n outside quotes is a reference. Ids without an entry keep their number."

	| idMap |
	idMap := { 1 -> 20. 2 -> 1. 12 -> 7 } asDictionary.
	{
		('load i64, ptr %p, align 8, !tbaa !1, !range !12' -> 'load i64, ptr %p, align 8, !tbaa !20, !range !7').
		('distinct !{!2, !3, !1}' -> 'distinct !{!1, !3, !20}').
		('!{!"a !1 \\22 !2", !1, i64 1}' -> '!{!"a !1 \\22 !2", !20, i64 1}').
		('call void @f!1()' -> 'call void @f!1()').
		('add i64 %a, 1' -> 'add i64 %a, 1') } do: [ :each |
		self
			assert: (LLVMModule remapMetadataReferencesIn: each key using: idMap)
			equals: each value ]
]
