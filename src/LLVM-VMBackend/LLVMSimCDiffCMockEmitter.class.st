"
Standalone separate-translation-unit C mock harness emitter (`c_mock.c`)
for `LLVMSimCDiffHarness`.

Implements all 63 `vm_*` intrinsics declared in `src/llvmir/include/vm_intrinsics.h`
with strict Spur64 NewSpace/OldSpace/PermSpace bounds checking, dirty-byte
recording, 513-word AtCache, ordered trace recording, and `cases.txt` execution
without LTO so `bytecodes.c` handlers are exercised across real ABI calls.
"
Class {
	#name : 'LLVMSimCDiffCMockEmitter',
	#superclass : 'Object',
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'emitting' }
LLVMSimCDiffCMockEmitter class >> emitForHandlers: handlers [

	^ self new emitForHandlers: handlers
]

{ #category : 'emitting' }
LLVMSimCDiffCMockEmitter class >> emitForHandlers: handlers toFile: aFileReference [

	| ref code |
	ref := aFileReference asFileReference.
	code := self emitForHandlers: handlers.
	ref ensureDelete.
	ref writeStreamDo: [ :ws | ws nextPutAll: code ]
]

{ #category : 'metadata' }
LLVMSimCDiffCMockEmitter class >> intrinsicNames [

	^ #(
		'vm_stack_pop' 'vm_stack_peek' 'vm_stack_peek_dyn' 'vm_stack_push'
		'vm_stack_replace_top' 'vm_stack_drop' 'vm_stack_drop_dyn' 'vm_stack_flush'
		'vm_imm_slot' 'vm_imm_u8' 'vm_imm_i8' 'vm_read_literal'
		'vm_read_method_header' 'vm_get_method' 'vm_get_receiver' 'vm_get_temp'
		'vm_set_temp' 'vm_get_temp_dyn' 'vm_set_temp_dyn' 'vm_frame_has_context'
		'vm_frame_context' 'vm_nil' 'vm_true' 'vm_false'
		'vm_hidden_roots' 'vm_special_selector' 'vm_special_nargs' 'vm_needs_write_barrier'
		'vm_at_cache_entry' 'vm_alloc_eden_try' 'vm_point_header' 'vm_mem_ldq'
		'vm_mem_ldw' 'vm_mem_ldbu' 'vm_mem_stq' 'vm_mem_stb'
		'vm_dispatch_next' 'vm_branch_rel' 'vm_branch_back_rel' 'vm_branch_if_true'
		'vm_branch_if_false' 'vm_cmp_branch_or_push' 'vm_try_fuse_push_one_add' 'vm_peek_next_op'
		'vm_has_tos' 'vm_send_selector' 'vm_send_super' 'vm_send_closure_value'
		'vm_return_method' 'vm_return_block' 'vm_cold_generic' 'vm_cold_arith_mixed'
		'vm_cold_float_box' 'vm_cold_marry_this_context' 'vm_cold_marry_for_closure' 'vm_cold_context_ivar'
		'vm_imm_i32' 'vm_imm_i32_1' 'vm_get_temp_fp_off' 'vm_set_temp_fp_off'
		'vm_branch_cond_i1' 'vm_send_pic' 'vm_send_pic_special'
	)
]

{ #category : 'private' }
LLVMSimCDiffCMockEmitter >> cNameOfHandlerEntry: anEntry [

	^ anEntry isString
		  ifTrue: [ anEntry ]
		  ifFalse: [ anEntry first ]
]

{ #category : 'private - sections' }
LLVMSimCDiffCMockEmitter >> emitCaseParserLoopBodyOn: ws [

	self
		emitLines: #(
			'        if (strncmp(line, "CASE\t", 5) == 0) {'
			'            reset_case();'
			'            char st_sel[128], mode_s[32];'
			'            if (sscanf(line + 5, "%127s\t%127s\t%127s\t%31s", g_cur_case, cur_handler, st_sel, mode_s) != 4) die("bad CASE");'
			'            if (strcmp(mode_s, "pass1Tos0") == 0) g_mode = MODE_P1_TOS0;'
			'            else if (strcmp(mode_s, "pass1Tos1") == 0) g_mode = MODE_P1_TOS1;'
			'            else if (strcmp(mode_s, "pass2") == 0) g_mode = MODE_PASS2;'
			'            else die("bad mode");'
			'        } else if (strncmp(line, "SET\t", 4) == 0) {'
			'            if (sscanf(line + 4,'
			'                "%" SCNd64 "\t%" SCNd64 "\t%" SCNu64 "\t%u\t%" SCNd64 "\t%" SCNd64 "\t%u\t%" SCNd64 "\t%" SCNd64 "\t%" SCNu64 "\t%" SCNu64 "\t%" SCNu64,'
			'                &g_receiver, &g_method, &g_method_header, &g_imm_slot,'
			'                &g_imm_i32, &g_imm_i32_1, &g_frame_has_ctx, &g_frame_ctx,'
			'                &g_hidden_roots, &g_free_start, &g_scavenge_thresh, &g_point_header) != 12) die("bad SET");'
			'        } else if (strncmp(line, "BYTES\t", 6) == 0) {'
			'            const char *hex = line + 6;'
			'            size_t hl = strlen(hex);'
			'            g_bytes_len = hl / 2;'
			'            for (size_t i = 0; i < g_bytes_len; i++) {'
			'                unsigned int bv = 0;'
			'                sscanf(hex + 2 * i, "%2x", &bv);'
			'                g_bytes[i] = (uint8_t)bv;'
			'            }'
			'        } else if (strncmp(line, "STACK\t", 6) == 0) {'
			'            char *p = line + 6;'
			'            while (*p) {'
			'                while (*p == '' '') p++;'
			'                if (!*p) break;'
			'                if (g_sp >= 256U) die("STACK parser overflow");'
			'                char *end = NULL;'
			'                g_stack[g_sp++] = strtoll(p, &end, 10);'
			'                p = end;'
			'            }'
			'        } else if (strncmp(line, "TEMPS\t", 6) == 0) {'
			'            char *p = line + 6;'
			'            while (*p) {'
			'                while (*p == '' '') p++;'
			'                if (!*p) break;'
			'                unsigned int idx = 0; int64_t val = 0; int n = 0;'
			'                if (sscanf(p, "%u:%" SCNd64 "%n", &idx, &val, &n) == 2 && idx < 64) {'
			'                    g_temps[idx] = val; p += n;'
			'                } else die("bad TEMPS");'
			'            }'
			'        } else if (strncmp(line, "FPTEMPS\t", 8) == 0) {'
			'            char *p = line + 8;'
			'            int cnt = 0;'
			'            while (*p) {'
			'                while (*p == '' '') p++;'
			'                if (!*p) break;'
			'                int64_t off = 0, val = 0; int n = 0;'
			'                if (sscanf(p, "%" SCNd64 ":%" SCNd64 "%n", &off, &val, &n) == 2 && cnt < 32) {'
			'                    g_fp_temps[cnt].used = 1; g_fp_temps[cnt].off = off; g_fp_temps[cnt].val = val; cnt++;'
			'                    p += n;'
			'                } else die("bad FPTEMPS");'
			'            }'
			'        } else if (strncmp(line, "LITS\t", 5) == 0) {'
			'            char *p = line + 5;'
			'            while (*p) {'
			'                while (*p == '' '') p++;'
			'                if (!*p) break;'
			'                unsigned int idx = 0; int64_t val = 0; int n = 0;'
			'                if (sscanf(p, "%u:%" SCNd64 "%n", &idx, &val, &n) == 2 && idx < 64) {'
			'                    g_literals[idx] = val; p += n;'
			'                } else die("bad LITS");'
			'            }'
			'        } else if (strncmp(line, "MEM64\t", 6) == 0) {'
			'            char *p = line + 6;'
			'            while (*p) {'
			'                while (*p == '' '') p++;'
			'                if (!*p) break;'
			'                uint64_t addr = 0, val = 0; int n = 0;'
			'                if (sscanf(p, "%" SCNx64 ":%" SCNx64 "%n", &addr, &val, &n) == 2) {'
			'                    memcpy(mem_ptr(addr, 8), &val, 8); p += n;'
			'                } else die("bad MEM64");'
			'            }'
			'        } else if (strncmp(line, "MEM8\t", 5) == 0) {'
			'            char *p = line + 5;'
			'            while (*p) {'
			'                while (*p == '' '') p++;'
			'                if (!*p) break;'
			'                uint64_t addr = 0; unsigned int val = 0; int n = 0;'
			'                if (sscanf(p, "%" SCNx64 ":%x%n", &addr, &val, &n) == 2) {'
			'                    *mem_ptr(addr, 1) = (uint8_t)val; p += n;'
			'                } else die("bad MEM8");'
			'            }'
			'        } else if (strncmp(line, "ATCACHE\t", 8) == 0) {'
			'            char *p = line + 8;'
			'            while (*p) {'
			'                while (*p == '' '') p++;'
			'                if (!*p) break;'
			'                unsigned int idx = 0; uint64_t val = 0; int n = 0;'
			'                if (sscanf(p, "%u:%" SCNx64 "%n", &idx, &val, &n) == 2 && idx < 513) {'
			'                    g_at_cache[idx] = val; p += n;'
			'                } else die("bad ATCACHE");'
			'            }'
			'        } else if (strcmp(line, "END") == 0) {' )
		on: ws.
	self emitCaseResultPrinterOn: ws.
	self emitLines: #( '        }' ) on: ws
]

{ #category : 'private - sections' }
LLVMSimCDiffCMockEmitter >> emitCaseResultPrinterOn: ws [

	self
		emitLines: #(
			'            HandlerFn fn = find_handler(cur_handler);'
			'            Oop ret = fn();'
			'            if (!g_has_cont) die("handler did not call terminating intrinsic");'
			'            if (ret != CONT_SENTINEL) die("handler did not return terminating continuation verbatim");'
			''
			'            qsort(g_dirty, g_dirty_cnt, sizeof(DirtyByte), cmp_dirty);'
			'            FpTempSlot active_fp[32];'
			'            int nfp = 0;'
			'            for (int i = 0; i < 32; i++) if (g_fp_temps[i].used) active_fp[nfp++] = g_fp_temps[i];'
			'            qsort(active_fp, (size_t)nfp, sizeof(FpTempSlot), cmp_fptemp);'
			''
			'            fprintf(fout, "RES\t%s\t%s\t%" PRIu64 "\t", g_cur_case, g_cont_line, g_free_start);'
			'            for (uint32_t i = 0; i < g_sp; i++) fprintf(fout, "%s%" PRId64, i ? "," : "", g_stack[i]);'
			'            fputc(''\t'', fout);'
			'            for (int i = 0; i < 32; i++) {'
			'                fprintf(fout, "%s%" PRId64, i ? "," : "", g_temps[i]);'
			'            }'
			'            fputc(''\t'', fout);'
			'            for (int i = 0; i < nfp; i++) {'
			'                fprintf(fout, "%s%" PRId64 ":%" PRId64, i ? "," : "", active_fp[i].off, active_fp[i].val);'
			'            }'
			'            fputc(''\t'', fout);'
			'            for (size_t i = 0; i < g_dirty_cnt; i++) {'
			'                uint8_t cur_val = *mem_ptr(g_dirty[i].addr, 1);'
			'                fprintf(fout, "%s%" PRIx64 ":%02x", i ? "," : "", g_dirty[i].addr, (unsigned int)cur_val);'
			'            }'
			'            fputc(''\t'', fout);'
			'            int first = 1;'
			'            for (int i = 0; i < 513; i++) {'
			'                if (g_at_cache[i] != 0) {'
			'                    fprintf(fout, "%s%d:%" PRIx64, first ? "" : ",", i, g_at_cache[i]);'
			'                    first = 0;'
			'                }'
			'            }'
			'            fprintf(fout, "\t%s\n", g_trace_buf);' )
		on: ws
]

{ #category : 'private - sections' }
LLVMSimCDiffCMockEmitter >> emitControlAndSendIntrinsicsOn: ws [

	self
		emitLines: #(
			'Oop vm_dispatch_next(uint32_t byte_len) {'
			'    char b[64]; snprintf(b, sizeof(b), "dispatchNext(%u)", byte_len);'
			'    return set_cont(b);'
			'}'
			'Oop vm_branch_rel(int32_t delta, uint32_t byte_len) {'
			'    char b[96]; snprintf(b, sizeof(b), "branchRel(%d,%u)", delta, byte_len);'
			'    return set_cont(b);'
			'}'
			'Oop vm_branch_back_rel(int32_t delta, uint32_t byte_len) {'
			'    char b[96]; snprintf(b, sizeof(b), "branchBackRel(%d,%u)", delta, byte_len);'
			'    return set_cont(b);'
			'}'
			'Oop vm_branch_if_true(Oop cond, int32_t delta, uint32_t byte_len) {'
			'    char b[128]; snprintf(b, sizeof(b), "branchIfTrue(%" PRId64 ",%d,%u)", cond, delta, byte_len);'
			'    return set_cont(b);'
			'}'
			'Oop vm_branch_if_false(Oop cond, int32_t delta, uint32_t byte_len) {'
			'    char b[128]; snprintf(b, sizeof(b), "branchIfFalse(%" PRId64 ",%d,%u)", cond, delta, byte_len);'
			'    return set_cont(b);'
			'}'
			'Oop vm_cmp_branch_or_push(uint32_t cond_bool, uint32_t byte_len) {'
			'    char b[96]; snprintf(b, sizeof(b), "cmpBranchOrPush(%u,%u)", cond_bool, byte_len);'
			'    return set_cont(b);'
			'}'
			''
			'uint32_t vm_try_fuse_push_one_add(void) {'
			'    uint32_t res = 0;'
			'    if (g_mode == MODE_P1_TOS1 && g_bytes_len > 1) {'
			'        uint8_t nxt = g_bytes[1];'
			'        if (nxt == 96U || nxt == 97U) res = nxt;'
			'    }'
			'    char b[64]; snprintf(b, sizeof(b), "vm_try_fuse_push_one_add()->%u", res);'
			'    trace_append(b);'
			'    return res;'
			'}'
			'uint32_t vm_peek_next_op(void) {'
			'    uint32_t res = (g_mode == MODE_PASS2) ? 0U : (g_bytes_len > 1 ? g_bytes[1] : 0U);'
			'    char b[64]; snprintf(b, sizeof(b), "vm_peek_next_op()->%u", res);'
			'    trace_append(b);'
			'    return res;'
			'}'
			'uint32_t vm_has_tos(void) {'
			'    uint32_t res = (g_mode == MODE_P1_TOS1) ? 1U : 0U;'
			'    char b[64]; snprintf(b, sizeof(b), "vm_has_tos()->%u", res);'
			'    trace_append(b);'
			'    return res;'
			'}'
			''
			'Oop vm_send_selector(Oop selector, uint32_t nargs, uint32_t byte_len) {'
			'    char b[128]; snprintf(b, sizeof(b), "sendSelector(%" PRId64 ",%u,%u)", selector, nargs, byte_len);'
			'    return set_cont(b);'
			'}'
			'Oop vm_send_super(Oop selector, uint32_t super_class_tag, uint32_t nargs, uint32_t byte_len) {'
			'    char b[160]; snprintf(b, sizeof(b), "sendSuper(%" PRId64 ",%u,%u,%u)", selector, super_class_tag, nargs, byte_len);'
			'    return set_cont(b);'
			'}'
			'Oop vm_send_closure_value(uint32_t nargs, uint32_t byte_len) {'
			'    char b[96]; snprintf(b, sizeof(b), "sendClosureValue(%u,%u)", nargs, byte_len);'
			'    return set_cont(b);'
			'}'
			'Oop vm_return_method(Oop val) {'
			'    char b[96]; snprintf(b, sizeof(b), "returnMethod(%" PRId64 ")", val);'
			'    return set_cont(b);'
			'}'
			'Oop vm_return_block(Oop val) {'
			'    char b[96]; snprintf(b, sizeof(b), "returnBlock(%" PRId64 ")", val);'
			'    return set_cont(b);'
			'}'
			'Oop vm_cold_generic(void) { return set_cont("coldGeneric()"); }'
			'Oop vm_cold_arith_mixed(void) { return set_cont("coldArithMixed()"); }'
			'Oop vm_cold_float_box(double val) {'
			'    uint64_t bits = 0; memcpy(&bits, &val, 8);'
			'    char b[96]; snprintf(b, sizeof(b), "coldFloatBox(0x%016" PRIx64 ")", bits);'
			'    return set_cont(b);'
			'}'
			'Oop vm_cold_marry_this_context(void) { return set_cont("coldMarryThisContext()"); }'
			'Oop vm_cold_marry_for_closure(uint32_t num_copied) {'
			'    char b[96]; snprintf(b, sizeof(b), "coldMarryForClosure(%u)", num_copied);'
			'    return set_cont(b);'
			'}'
			'Oop vm_cold_context_ivar(uint32_t idx) {'
			'    char b[96]; snprintf(b, sizeof(b), "coldContextIvar(%u)", idx);'
			'    return set_cont(b);'
			'}'
			'' )
		on: ws
]

{ #category : 'emitting' }
LLVMSimCDiffCMockEmitter >> emitForHandlers: handlers [

	^ String streamContents: [ :ws |
		  self emitForHandlers: handlers on: ws ]
]

{ #category : 'emitting' }
LLVMSimCDiffCMockEmitter >> emitForHandlers: handlers on: ws [

	handlers isEmpty ifTrue: [
		self error: 'LLVMSimCDiffCMockEmitter requires at least one handler' ].
	self
		emitHeaderAndStateOn: ws;
		emitHandlerTableFor: handlers on: ws;
		emitMemoryAndTraceHelpersOn: ws;
		emitStackIntrinsicsOn: ws;
		emitImmediateAndFrameIntrinsicsOn: ws;
		emitObjectAndMemoryIntrinsicsOn: ws;
		emitControlAndSendIntrinsicsOn: ws;
		emitPass2IntrinsicsOn: ws;
		emitMainAndResetOn: ws
]

{ #category : 'private - sections' }
LLVMSimCDiffCMockEmitter >> emitHandlerTableFor: handlers on: ws [

	handlers do: [ :entry |
		| cname |
		cname := self cNameOfHandlerEntry: entry.
		ws
			nextPutAll: 'extern Oop ';
			nextPutAll: cname;
			nextPutAll: '(void);';
			lf ].
	ws lf.
	self
		emitLines: #(
			'typedef Oop (*HandlerFn)(void);'
			'typedef struct { const char *name; HandlerFn fn; } HandlerEntry;'
			'static const HandlerEntry kHandlers[] = {' )
		on: ws.
	handlers do: [ :entry |
		| cname |
		cname := self cNameOfHandlerEntry: entry.
		ws
			nextPutAll: '    { "';
			nextPutAll: cname;
			nextPutAll: '", ';
			nextPutAll: cname;
			nextPutAll: ' },';
			lf ].
	self
		emitLines: #(
			'};'
			'static const size_t kNumHandlers = sizeof(kHandlers) / sizeof(kHandlers[0]);'
			'' )
		on: ws
]

{ #category : 'private - sections' }
LLVMSimCDiffCMockEmitter >> emitHeaderAndStateOn: ws [

	self
		emitLines: #(
			'/* Auto-generated C mock harness for LLVMSimCDiffCMockEmitter (compiled separately from bytecodes.c) */'
			'#include "spur64_types.h"'
			'#include "vm_intrinsics.h"'
			'#include <inttypes.h>'
			'#include <stdint.h>'
			'#include <stdio.h>'
			'#include <stdlib.h>'
			'#include <string.h>'
			''
			'#define CONT_SENTINEL ((Oop)0x55AA123456780001LL)'
			'#define NEW_BASE  0x00100000ULL'
			'#define NEW_SIZE  0x00100000ULL'
			'#define OLD_BASE  0x10000000ULL'
			'#define OLD_SIZE  0x00100000ULL'
			'#define PERM_BASE 0x20000000000ULL'
			'#define PERM_SIZE 0x00040000ULL'
			''
			'#define MODE_P1_TOS0 0'
			'#define MODE_P1_TOS1 1'
			'#define MODE_PASS2   2'
			'' )
		on: ws
]

{ #category : 'private - sections' }
LLVMSimCDiffCMockEmitter >> emitImmediateAndFrameIntrinsicsOn: ws [

	self
		emitLines: #(
			'uint32_t vm_imm_slot(void) {'
			'    char b[64]; snprintf(b, sizeof(b), "vm_imm_slot()->%u", g_imm_slot);'
			'    trace_append(b);'
			'    return g_imm_slot;'
			'}'
			'uint32_t vm_imm_u8(uint32_t offset) {'
			'    if (offset >= g_bytes_len) die("vm_imm_u8 OOB");'
			'    uint32_t v = g_bytes[offset];'
			'    char b[64]; snprintf(b, sizeof(b), "vm_imm_u8(%u)->%u", offset, v);'
			'    trace_append(b);'
			'    return v;'
			'}'
			'int32_t vm_imm_i8(uint32_t offset) {'
			'    if (offset >= g_bytes_len) die("vm_imm_i8 OOB");'
			'    int32_t v = (int32_t)(int8_t)g_bytes[offset];'
			'    char b[64]; snprintf(b, sizeof(b), "vm_imm_i8(%u)->%d", offset, v);'
			'    trace_append(b);'
			'    return v;'
			'}'
			'Oop vm_read_literal(uint32_t idx) {'
			'    if (idx >= 64) die("vm_read_literal OOB");'
			'    Oop v = g_literals[idx];'
			'    char b[128]; snprintf(b, sizeof(b), "vm_read_literal(%u)->%" PRId64, idx, v);'
			'    trace_append(b);'
			'    return v;'
			'}'
			'uint64_t vm_read_method_header(void) {'
			'    char b[128]; snprintf(b, sizeof(b), "vm_read_method_header()->%" PRIu64, g_method_header);'
			'    trace_append(b);'
			'    return g_method_header;'
			'}'
			'Oop vm_get_method(void) {'
			'    char b[128]; snprintf(b, sizeof(b), "vm_get_method()->%" PRId64, g_method);'
			'    trace_append(b);'
			'    return g_method;'
			'}'
			''
			'Oop vm_get_receiver(void) {'
			'    char b[128]; snprintf(b, sizeof(b), "vm_get_receiver()->%" PRId64, g_receiver);'
			'    trace_append(b);'
			'    return g_receiver;'
			'}'
			'Oop vm_get_temp(uint32_t idx) {'
			'    if (idx >= 64) die("vm_get_temp OOB");'
			'    Oop v = g_temps[idx];'
			'    char b[128]; snprintf(b, sizeof(b), "vm_get_temp(%u)->%" PRId64, idx, v);'
			'    trace_append(b);'
			'    return v;'
			'}'
			'void vm_set_temp(uint32_t idx, Oop val) {'
			'    if (idx >= 64) die("vm_set_temp OOB");'
			'    g_temps[idx] = val;'
			'    char b[128]; snprintf(b, sizeof(b), "vm_set_temp(%u,%" PRId64 ")", idx, val);'
			'    trace_append(b);'
			'}'
			'Oop vm_get_temp_dyn(uint32_t idx) {'
			'    if (idx >= 64) die("vm_get_temp_dyn OOB");'
			'    Oop v = g_temps[idx];'
			'    char b[128]; snprintf(b, sizeof(b), "vm_get_temp_dyn(%u)->%" PRId64, idx, v);'
			'    trace_append(b);'
			'    return v;'
			'}'
			'void vm_set_temp_dyn(uint32_t idx, Oop val) {'
			'    if (idx >= 64) die("vm_set_temp_dyn OOB");'
			'    g_temps[idx] = val;'
			'    char b[128]; snprintf(b, sizeof(b), "vm_set_temp_dyn(%u,%" PRId64 ")", idx, val);'
			'    trace_append(b);'
			'}'
			'uint32_t vm_frame_has_context(void) {'
			'    char b[64]; snprintf(b, sizeof(b), "vm_frame_has_context()->%u", g_frame_has_ctx);'
			'    trace_append(b);'
			'    return g_frame_has_ctx;'
			'}'
			'Oop vm_frame_context(void) {'
			'    char b[128]; snprintf(b, sizeof(b), "vm_frame_context()->%" PRId64, g_frame_ctx);'
			'    trace_append(b);'
			'    return g_frame_ctx;'
			'}'
			'' )
		on: ws
]

{ #category : 'private' }
LLVMSimCDiffCMockEmitter >> emitLines: anArrayOfStrings on: ws [

	anArrayOfStrings do: [ :ln |
		ws
			nextPutAll: ln;
			lf ]
]

{ #category : 'private - sections' }
LLVMSimCDiffCMockEmitter >> emitMainAndResetOn: ws [

	self
		emitLines: #(
			'static HandlerFn find_handler(const char *name) {'
			'    for (size_t i = 0; i < kNumHandlers; i++) {'
			'        if (strcmp(kHandlers[i].name, name) == 0) return kHandlers[i].fn;'
			'    }'
			'    fprintf(stderr, "Unknown handler: %s\n", name);'
			'    abort();'
			'}'
			''
			'static void reset_case(void) {'
			'    memset(g_new_mem, 0, NEW_SIZE);'
			'    memset(g_old_mem, 0, OLD_SIZE);'
			'    memset(g_perm_mem, 0, PERM_SIZE);'
			'    memset(g_at_cache, 0, 513 * sizeof(uint64_t));'
			'    memset(g_literals, 0, sizeof(g_literals));'
			'    memset(g_temps, 0, sizeof(g_temps));'
			'    memset(g_fp_temps, 0, sizeof(g_fp_temps));'
			'    memset(g_bytes, 0, sizeof(g_bytes));'
			'    g_bytes_len = 0;'
			'    g_sp = 0;'
			'    g_flushed = 0;'
			'    g_has_cont = 0;'
			'    g_cont_line[0] = ''\0'';'
			'    g_trace_len = 0;'
			'    g_trace_buf[0] = ''\0'';'
			'    g_dirty_cnt = 0;'
			'}'
			''
			'int main(int argc, char **argv) {'
			'    if (argc != 3) {'
			'        fprintf(stderr, "Usage: %s <cases.txt> <out.txt>\n", argv[0]);'
			'        return 2;'
			'    }'
			'    g_new_mem = (uint8_t *)calloc(1, NEW_SIZE);'
			'    g_old_mem = (uint8_t *)calloc(1, OLD_SIZE);'
			'    g_perm_mem = (uint8_t *)calloc(1, PERM_SIZE);'
			'    g_at_cache = (uint64_t *)calloc(513, sizeof(uint64_t));'
			'    if (!g_new_mem || !g_old_mem || !g_perm_mem || !g_at_cache) return 3;'
			''
			'    FILE *fin = fopen(argv[1], "r");'
			'    FILE *fout = fopen(argv[2], "w");'
			'    if (!fin || !fout) return 4;'
			''
			'    static char line[262144];'
			'    char cur_handler[128] = "";'
			'    while (fgets(line, sizeof(line), fin)) {'
			'        size_t len = strlen(line);'
			'        while (len > 0 && (line[len - 1] == ''\n'' || line[len - 1] == ''\r'')) line[--len] = ''\0'';'
			'        if (len == 0) continue;'
			'' )
		on: ws.
	self emitCaseParserLoopBodyOn: ws.
	self
		emitLines: #(
			'    }'
			'    fclose(fin);'
			'    fclose(fout);'
			'    free(g_new_mem); free(g_old_mem); free(g_perm_mem); free(g_at_cache);'
			'    return 0;'
			'}' )
		on: ws
]

{ #category : 'private - sections' }
LLVMSimCDiffCMockEmitter >> emitMemoryAndTraceHelpersOn: ws [

	self
		emitLines: #(
			'static const Oop kNilObj = 0x10000000LL;'
			'static const Oop kFalseObj = 0x10000010LL;'
			'static const Oop kTrueObj = 0x10000020LL;'
			'static const uint32_t kSpecialNargs[32] = {'
			'    1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,'
			'    1,2,0,0,1,0,1,0,1,0,1,1,0,1,0,0'
			'};'
			''
			'typedef struct { int64_t off; Oop val; int used; } FpTempSlot;'
			'typedef struct { uint64_t addr; uint8_t val; } DirtyByte;'
			''
			'static uint8_t *g_new_mem = NULL;'
			'static uint8_t *g_old_mem = NULL;'
			'static uint8_t *g_perm_mem = NULL;'
			'static uint64_t *g_at_cache = NULL; /* malloc''d 513 words */'
			''
			'static int g_mode = MODE_P1_TOS1;'
			'static Oop g_stack[256];'
			'static uint32_t g_sp = 0;'
			'static int g_flushed = 0;'
			'static Oop g_receiver = 0;'
			'static Oop g_method = 0;'
			'static uint64_t g_method_header = 0;'
			'static Oop g_literals[64];'
			'static Oop g_temps[64];'
			'static FpTempSlot g_fp_temps[32];'
			'static uint32_t g_frame_has_ctx = 0;'
			'static Oop g_frame_ctx = 0;'
			'static uint32_t g_imm_slot = 0;'
			'static uint8_t g_bytes[256];'
			'static size_t g_bytes_len = 0;'
			'static int64_t g_imm_i32 = 0;'
			'static int64_t g_imm_i32_1 = 0;'
			'static Oop g_hidden_roots = 0;'
			'static uint64_t g_free_start = 0x00180000ULL;'
			'static uint64_t g_scavenge_thresh = 0x001F0000ULL;'
			'static uint64_t g_point_header = 0;'
			'static char g_cur_case[128] = "";'
			''
			'static int g_has_cont = 0;'
			'static char g_cont_line[512];'
			'static char g_trace_buf[65536];'
			'static size_t g_trace_len = 0;'
			'static DirtyByte g_dirty[4096];'
			'static size_t g_dirty_cnt = 0;'
			''
			'static void die(const char *msg) {'
			'    fprintf(stderr, "C_MOCK_FATAL [%s]: %s\n", g_cur_case, msg);'
			'    abort();'
			'}'
			''
			'static void trace_append(const char *s) {'
			'    size_t n = strlen(s);'
			'    if (g_trace_len + n + 2 >= sizeof(g_trace_buf)) die("trace buffer overflow");'
			'    if (g_trace_len > 0) g_trace_buf[g_trace_len++] = '';'';'
			'    memcpy(g_trace_buf + g_trace_len, s, n);'
			'    g_trace_len += n;'
			'    g_trace_buf[g_trace_len] = ''\0'';'
			'}'
			''
			'static uint8_t *mem_ptr(uint64_t addr, size_t sz) {'
			'    if (addr >= NEW_BASE && addr + sz <= NEW_BASE + NEW_SIZE && addr + sz >= addr) {'
			'        return g_new_mem + (addr - NEW_BASE);'
			'    }'
			'    if (addr >= OLD_BASE && addr + sz <= OLD_BASE + OLD_SIZE && addr + sz >= addr) {'
			'        return g_old_mem + (addr - OLD_BASE);'
			'    }'
			'    if (addr >= PERM_BASE && addr + sz <= PERM_BASE + PERM_SIZE && addr + sz >= addr) {'
			'        return g_perm_mem + (addr - PERM_BASE);'
			'    }'
			'    fprintf(stderr, "C_MOCK_FATAL [%s]: unmapped memory access addr=0x%" PRIx64 " sz=%zu\n", g_cur_case, addr, sz);'
			'    abort();'
			'}'
			''
			'static void record_dirty(uint64_t addr, uint8_t v) {'
			'    for (size_t i = 0; i < g_dirty_cnt; i++) {'
			'        if (g_dirty[i].addr == addr) { g_dirty[i].val = v; return; }'
			'    }'
			'    if (g_dirty_cnt >= 4096) die("dirty byte buffer overflow");'
			'    g_dirty[g_dirty_cnt].addr = addr;'
			'    g_dirty[g_dirty_cnt].val = v;'
			'    g_dirty_cnt++;'
			'}'
			''
			'static int cmp_dirty(const void *a, const void *b) {'
			'    const DirtyByte *x = (const DirtyByte *)a, *y = (const DirtyByte *)b;'
			'    return (x->addr > y->addr) - (x->addr < y->addr);'
			'}'
			''
			'static int cmp_fptemp(const void *a, const void *b) {'
			'    const FpTempSlot *x = (const FpTempSlot *)a, *y = (const FpTempSlot *)b;'
			'    return (x->off > y->off) - (x->off < y->off);'
			'}'
			''
			'static Oop set_cont(const char *kind_and_args) {'
			'    if (g_has_cont) die("handler invoked more than one terminating intrinsic");'
			'    g_has_cont = 1;'
			'    snprintf(g_cont_line, sizeof(g_cont_line), "%s", kind_and_args);'
			'    trace_append(kind_and_args);'
			'    return CONT_SENTINEL;'
			'}'
			'' )
		on: ws
]

{ #category : 'private - sections' }
LLVMSimCDiffCMockEmitter >> emitObjectAndMemoryIntrinsicsOn: ws [

	self
		emitLines: #(
			'Oop vm_nil(void) {'
			'    char b[64]; snprintf(b, sizeof(b), "vm_nil()->%" PRId64, kNilObj);'
			'    trace_append(b);'
			'    return kNilObj;'
			'}'
			'Oop vm_true(void) {'
			'    char b[64]; snprintf(b, sizeof(b), "vm_true()->%" PRId64, kTrueObj);'
			'    trace_append(b);'
			'    return kTrueObj;'
			'}'
			'Oop vm_false(void) {'
			'    char b[64]; snprintf(b, sizeof(b), "vm_false()->%" PRId64, kFalseObj);'
			'    trace_append(b);'
			'    return kFalseObj;'
			'}'
			'Oop vm_hidden_roots(void) {'
			'    char b[128]; snprintf(b, sizeof(b), "vm_hidden_roots()->%" PRId64, g_hidden_roots);'
			'    trace_append(b);'
			'    return g_hidden_roots;'
			'}'
			'Oop vm_special_selector(uint32_t idx) {'
			'    if (idx >= 32) die("vm_special_selector OOB");'
			'    Oop v = (Oop)(0x10000030ULL + (uint64_t)idx * 16ULL);'
			'    char b[128]; snprintf(b, sizeof(b), "vm_special_selector(%u)->%" PRId64, idx, v);'
			'    trace_append(b);'
			'    return v;'
			'}'
			'uint32_t vm_special_nargs(uint32_t idx) {'
			'    if (idx >= 32) die("vm_special_nargs OOB");'
			'    uint32_t v = kSpecialNargs[idx];'
			'    char b[64]; snprintf(b, sizeof(b), "vm_special_nargs(%u)->%u", idx, v);'
			'    trace_append(b);'
			'    return v;'
			'}'
			'uint32_t vm_needs_write_barrier(Oop rcvr, uint32_t header_lo, Oop val) {'
			'    uint64_t rU = (uint64_t)rcvr;'
			'    uint64_t vU = (uint64_t)val;'
			'    uint32_t needs = 0;'
			'    if ((vU & 7ULL) == 0ULL) {'
			'        if (rU >= PERM_BASE) {'
			'            needs = 1;'
			'        } else if (((rU & 0xFF000000ULL) == 0x10000000ULL)'
			'                   && ((vU & 0xFF000000ULL) == 0ULL)'
			'                   && (vU >= NEW_BASE)'
			'                   && ((header_lo & SPUR_REMEMBERED_BIT) == 0U)) {'
			'            needs = 1;'
			'        }'
			'    }'
			'    char b[160]; snprintf(b, sizeof(b), "vm_needs_write_barrier(%" PRId64 ",%u,%" PRId64 ")->%u", rcvr, header_lo, val, needs);'
			'    trace_append(b);'
			'    return needs;'
			'}'
			'uint64_t *vm_at_cache_entry(Oop rcvr, uint32_t is_put) {'
			'    uint32_t base_idx = (uint32_t)(((uint64_t)rcvr >> 1) & 252ULL) + (is_put == 1U ? 256U : 0U);'
			'    char b[128]; snprintf(b, sizeof(b), "vm_at_cache_entry(%" PRId64 ",%u)->%u", rcvr, is_put, base_idx);'
			'    trace_append(b);'
			'    return &g_at_cache[base_idx];'
			'}'
			'Oop vm_alloc_eden_try(uint64_t bytes, uint64_t headroom) {'
			'    uint64_t nfs = g_free_start + bytes;'
			'    uint64_t chk = nfs + headroom;'
			'    Oop res = 0;'
			'    if (chk <= g_scavenge_thresh) {'
			'        res = (Oop)g_free_start;'
			'        g_free_start = nfs;'
			'    }'
			'    char b[160]; snprintf(b, sizeof(b), "vm_alloc_eden_try(%" PRIu64 ",%" PRIu64 ")->%" PRId64, bytes, headroom, res);'
			'    trace_append(b);'
			'    return res;'
			'}'
			'uint64_t vm_point_header(void) {'
			'    char b[128]; snprintf(b, sizeof(b), "vm_point_header()->%" PRIu64, g_point_header);'
			'    trace_append(b);'
			'    return g_point_header;'
			'}'
			''
			'uint64_t vm_mem_ldq(Oop base, int64_t byte_off) {'
			'    uint64_t addr = (uint64_t)((int64_t)base + byte_off);'
			'    uint64_t v; memcpy(&v, mem_ptr(addr, 8), 8);'
			'    char b[160]; snprintf(b, sizeof(b), "vm_mem_ldq(%" PRId64 ",%" PRId64 ")->%" PRIu64, base, byte_off, v);'
			'    trace_append(b);'
			'    return v;'
			'}'
			'uint32_t vm_mem_ldw(Oop base, int64_t byte_off) {'
			'    uint64_t addr = (uint64_t)((int64_t)base + byte_off);'
			'    uint32_t v; memcpy(&v, mem_ptr(addr, 4), 4);'
			'    char b[160]; snprintf(b, sizeof(b), "vm_mem_ldw(%" PRId64 ",%" PRId64 ")->%u", base, byte_off, v);'
			'    trace_append(b);'
			'    return v;'
			'}'
			'uint32_t vm_mem_ldbu(Oop base, int64_t byte_off) {'
			'    uint64_t addr = (uint64_t)((int64_t)base + byte_off);'
			'    uint32_t v = *mem_ptr(addr, 1);'
			'    char b[160]; snprintf(b, sizeof(b), "vm_mem_ldbu(%" PRId64 ",%" PRId64 ")->%u", base, byte_off, v);'
			'    trace_append(b);'
			'    return v;'
			'}'
			'void vm_mem_stq(Oop base, int64_t byte_off, uint64_t val) {'
			'    uint64_t addr = (uint64_t)((int64_t)base + byte_off);'
			'    uint8_t *p = mem_ptr(addr, 8);'
			'    memcpy(p, &val, 8);'
			'    for (int i = 0; i < 8; i++) record_dirty(addr + (uint64_t)i, p[i]);'
			'    char b[160]; snprintf(b, sizeof(b), "vm_mem_stq(%" PRId64 ",%" PRId64 ",%" PRIu64 ")", base, byte_off, val);'
			'    trace_append(b);'
			'}'
			'void vm_mem_stb(Oop base, int64_t byte_off, uint32_t val) {'
			'    uint64_t addr = (uint64_t)((int64_t)base + byte_off);'
			'    uint8_t *p = mem_ptr(addr, 1);'
			'    *p = (uint8_t)(val & 0xFFU);'
			'    record_dirty(addr, *p);'
			'    char b[160]; snprintf(b, sizeof(b), "vm_mem_stb(%" PRId64 ",%" PRId64 ",%u)", base, byte_off, val);'
			'    trace_append(b);'
			'}'
			'' )
		on: ws
]

{ #category : 'private - sections' }
LLVMSimCDiffCMockEmitter >> emitPass2IntrinsicsOn: ws [

	self
		emitLines: #(
			'int64_t vm_imm_i32(void) {'
			'    if (g_mode != MODE_PASS2) die("vm_imm_i32 requires pass2");'
			'    char b[96]; snprintf(b, sizeof(b), "vm_imm_i32()->%" PRId64, g_imm_i32);'
			'    trace_append(b);'
			'    return g_imm_i32;'
			'}'
			'int64_t vm_imm_i32_1(void) {'
			'    if (g_mode != MODE_PASS2) die("vm_imm_i32_1 requires pass2");'
			'    char b[96]; snprintf(b, sizeof(b), "vm_imm_i32_1()->%" PRId64, g_imm_i32_1);'
			'    trace_append(b);'
			'    return g_imm_i32_1;'
			'}'
			'Oop vm_get_temp_fp_off(int64_t fp_off) {'
			'    if (g_mode != MODE_PASS2) die("vm_get_temp_fp_off requires pass2");'
			'    for (int i = 0; i < 32; i++) {'
			'        if (g_fp_temps[i].used && g_fp_temps[i].off == fp_off) {'
			'            Oop v = g_fp_temps[i].val;'
			'            char b[128]; snprintf(b, sizeof(b), "vm_get_temp_fp_off(%" PRId64 ")->%" PRId64, fp_off, v);'
			'            trace_append(b);'
			'            return v;'
			'        }'
			'    }'
			'    die("fpTemp not found");'
			'    return 0;'
			'}'
			'void vm_set_temp_fp_off(int64_t fp_off, Oop val) {'
			'    if (g_mode != MODE_PASS2) die("vm_set_temp_fp_off requires pass2");'
			'    int slot = -1;'
			'    for (int i = 0; i < 32; i++) {'
			'        if (g_fp_temps[i].used && g_fp_temps[i].off == fp_off) { slot = i; break; }'
			'        if (!g_fp_temps[i].used && slot < 0) slot = i;'
			'    }'
			'    if (slot < 0) die("fpTemp table full");'
			'    g_fp_temps[slot].used = 1;'
			'    g_fp_temps[slot].off = fp_off;'
			'    g_fp_temps[slot].val = val;'
			'    char b[128]; snprintf(b, sizeof(b), "vm_set_temp_fp_off(%" PRId64 ",%" PRId64 ")", fp_off, val);'
			'    trace_append(b);'
			'}'
			'Oop vm_branch_cond_i1(uint32_t take_branch) {'
			'    if (g_mode != MODE_PASS2) die("vm_branch_cond_i1 requires pass2");'
			'    char b[64]; snprintf(b, sizeof(b), "branchCondI1(%u)", take_branch);'
			'    return set_cont(b);'
			'}'
			'Oop vm_send_pic(uint32_t nargs) {'
			'    if (g_mode != MODE_PASS2) die("vm_send_pic requires pass2");'
			'    char b[64]; snprintf(b, sizeof(b), "sendPic(%u)", nargs);'
			'    return set_cont(b);'
			'}'
			'Oop vm_send_pic_special(uint32_t nargs) {'
			'    if (g_mode != MODE_PASS2) die("vm_send_pic_special requires pass2");'
			'    char b[64]; snprintf(b, sizeof(b), "sendPicSpecial(%u)", nargs);'
			'    return set_cont(b);'
			'}'
			'' )
		on: ws
]

{ #category : 'private - sections' }
LLVMSimCDiffCMockEmitter >> emitStackIntrinsicsOn: ws [

	self
		emitLines: #(
			'/* ---- 63 vm_* Intrinsics ---- */'
			'Oop vm_stack_pop(void) {'
			'    if (g_sp == 0U) die("stack underflow in vm_stack_pop");'
			'    Oop v = g_stack[--g_sp];'
			'    char b[128]; snprintf(b, sizeof(b), "vm_stack_pop()->%" PRId64, v);'
			'    trace_append(b);'
			'    return v;'
			'}'
			'Oop vm_stack_peek(uint32_t depth) {'
			'    if (depth >= g_sp) die("stack underflow in vm_stack_peek");'
			'    Oop v = g_stack[g_sp - 1U - depth];'
			'    char b[128]; snprintf(b, sizeof(b), "vm_stack_peek(%u)->%" PRId64, depth, v);'
			'    trace_append(b);'
			'    return v;'
			'}'
			'Oop vm_stack_peek_dyn(uint32_t depth) {'
			'    if (!g_flushed) die("vm_stack_peek_dyn before vm_stack_flush");'
			'    if (depth >= g_sp) die("stack underflow in vm_stack_peek_dyn");'
			'    Oop v = g_stack[g_sp - 1U - depth];'
			'    char b[128]; snprintf(b, sizeof(b), "vm_stack_peek_dyn(%u)->%" PRId64, depth, v);'
			'    trace_append(b);'
			'    return v;'
			'}'
			'void vm_stack_push(Oop value) {'
			'    if (g_sp >= 256U) die("stack overflow");'
			'    g_stack[g_sp++] = value;'
			'    char b[128]; snprintf(b, sizeof(b), "vm_stack_push(%" PRId64 ")", value);'
			'    trace_append(b);'
			'}'
			'void vm_stack_replace_top(Oop value) {'
			'    if (g_sp == 0U) die("stack empty in vm_stack_replace_top");'
			'    g_stack[g_sp - 1U] = value;'
			'    char b[128]; snprintf(b, sizeof(b), "vm_stack_replace_top(%" PRId64 ")", value);'
			'    trace_append(b);'
			'}'
			'void vm_stack_drop(uint32_t count) {'
			'    if (count > g_sp) die("stack underflow in vm_stack_drop");'
			'    g_sp -= count;'
			'    char b[128]; snprintf(b, sizeof(b), "vm_stack_drop(%u)", count);'
			'    trace_append(b);'
			'}'
			'void vm_stack_drop_dyn(uint32_t count) {'
			'    if (!g_flushed) die("vm_stack_drop_dyn before vm_stack_flush");'
			'    if (count > g_sp) die("stack underflow in vm_stack_drop_dyn");'
			'    g_sp -= count;'
			'    char b[128]; snprintf(b, sizeof(b), "vm_stack_drop_dyn(%u)", count);'
			'    trace_append(b);'
			'}'
			'void vm_stack_flush(void) {'
			'    g_flushed = 1;'
			'    trace_append("vm_stack_flush()");'
			'}'
			'' )
		on: ws
]
