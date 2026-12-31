/* SPDX-License-Identifier: AGPL-3.0-or-later */
/* Minimal x86-64 PVH boot stub for QEMU bare-metal verification of lean-silicon */

.section .note.pvh, "a", @note
.align 4
.long 4                 /* namesz: "Xen\0" */
.long 4                 /* descsz: 32-bit phys entry */
.long 18                /* XEN_ELFNOTE_PHYS32_ENTRY */
.asciz "Xen"
.align 4
.long _start32

.section .text.boot, "ax"
.code32
.global _start32
_start32:
    cli
    /* Identity-map first 16 MiB using 2 MiB huge pages */
    movl $pvh_pdpt, %eax
    orl  $0x03, %eax
    movl %eax, pvh_pml4

    movl $pvh_pd, %eax
    orl  $0x03, %eax
    movl %eax, pvh_pdpt

    movl $0, %ecx
1:
    movl %ecx, %eax
    shll $21, %eax          /* ecx * 2 MiB */
    orl  $0x83, %eax        /* Present | RW | PS (2 MiB) */
    movl %eax, pvh_pd(,%ecx,8)
    movl $0, pvh_pd+4(,%ecx,8)
    incl %ecx
    cmpl $8, %ecx
    jl 1b

    /* Enable PAE */
    movl %cr4, %eax
    orl  $(1 << 5), %eax
    movl %eax, %cr4

    /* Load PML4 */
    movl $pvh_pml4, %eax
    movl %eax, %cr3

    /* Enable Long Mode (IA32_EFER.LME) */
    movl $0xC0000080, %ecx
    rdmsr
    orl  $(1 << 8), %eax
    wrmsr

    /* Enable Paging + Protected Mode */
    movl %cr0, %eax
    orl  $0x80000001, %eax
    movl %eax, %cr0

    /* Load 64-bit GDT and far-jump to 64-bit code segment 0x08 */
    lgdt pvh_gdtr
    ljmp $0x08, $_start64

.code64
_start64:
    movw $0x10, %ax
    movw %ax, %ds
    movw %ax, %es
    movw %ax, %ss
    xorw %ax, %ax
    movw %ax, %fs
    movw %ax, %gs

    /* 16-byte aligned stack before `call` (SysV AMD64 ABI) */
    leaq pvh_stack_top(%rip), %rsp
    andq $-16, %rsp
    xorq %rbp, %rbp

    /* Enable SSE/SSE2 (CR0.EM=0, CR0.MP=1; CR4.OSFXSR=1, CR4.OSXMMEXCPT=1) for Float/CGRect */
    movq %cr0, %rax
    andq $~(1 << 2), %rax
    orq  $(1 << 1), %rax
    movq %rax, %cr0
    movq %cr4, %rax
    orq  $((1 << 9) | (1 << 10)), %rax
    movq %rax, %cr4

    call qemu_test_main

    /* Report exit status via QEMU isa-debug-exit at port 0xf4:
       QEMU exits with ((val << 1) | 1); we write (rc + 16), so rc=0 -> exit 33 */
    movl %eax, %eax
    addl $16, %eax
    movw $0xf4, %dx
    outl %eax, %dx
2:
    hlt
    jmp 2b

.section .rodata
.align 8
pvh_gdt:
    .quad 0x0000000000000000  /* 0x00: null */
    .quad 0x00AF9A000000FFFF  /* 0x08: 64-bit code */
    .quad 0x00AF92000000FFFF  /* 0x10: 64-bit data */
pvh_gdtr:
    .word (pvh_gdtr - pvh_gdt - 1)
    .quad pvh_gdt

.section .bss
.align 4096
pvh_pml4:
    .space 4096
pvh_pdpt:
    .space 4096
pvh_pd:
    .space 4096
.align 16
pvh_stack:
    .space 65536
pvh_stack_top:
