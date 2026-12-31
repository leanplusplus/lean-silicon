/* SPDX-License-Identifier: AGPL-3.0-or-later */
/* Minimal ARMv8.0-A bare-metal boot stub for QEMU `-M virt` (`-cpu cortex-a53` & `-cpu max`):
   - Drops EL2 -> EL1h if entered at EL2
   - Enables FP/SIMD (`CPACR_EL1.FPEN = 3`)
   - Installs a 2-entry Level-1 1 GiB identity page table:
       [0x0000_0000..0x3FFF_FFFF] Device-nGnRnE (PL011 UART @ 0x0900_0000)
       [0x4000_0000..0x7FFF_FFFF] Normal WBWA Inner-Shareable RAM (unaligned LDR/STR enabled)
   - Calls `qemu_arm64_test_main` and exits QEMU via A64 semihosting (`HLT #0xF000`). */

.section .text.boot, "ax"
.global _start
_start:
    /* If entered at EL2, drop cleanly to EL1h */
    mrs x0, CurrentEL
    lsr x0, x0, #2
    cmp x0, #2
    b.ne 1f
    mov x0, #(1 << 31)          /* HCR_EL2.RW = 1 (EL1 is AArch64) */
    msr hcr_el2, x0
    mov x0, #0x3c5              /* DAIF masked, EL1h */
    msr spsr_el2, x0
    adr x0, 1f
    msr elr_el2, x0
    eret
1:
    /* Enable FP/SIMD at EL1 & EL0 (CPACR_EL1.FPEN = 0b11) */
    mov x0, #(3 << 20)
    msr cpacr_el1, x0
    isb

    /* Zero .bss BEFORE populating arm64_l1_pt (which lives in .bss) */
    adrp x0, __bss_start
    add  x0, x0, :lo12:__bss_start
    adrp x1, __bss_end
    add  x1, x1, :lo12:__bss_end
2:
    cmp  x0, x1
    b.hs 3f
    str  xzr, [x0], #8
    b    2b
3:
    /* Populate L1 page table (T0SZ=25 -> 39-bit VA, 4 KiB granule, 1 GiB L1 blocks) */
    adrp x0, arm64_l1_pt
    add  x0, x0, :lo12:arm64_l1_pt
    /* Entry 0: 0x0000_0000..0x3FFF_FFFF -> Device-nGnRnE (AttrIndx=0, AF=1, Block=0b01) */
    mov  x1, #0x401
    str  x1, [x0, #0]
    /* Entry 1: 0x4000_0000..0x7FFF_FFFF -> Normal WBWA IS (AttrIndx=1, SH=3, AF=1, Block=0b01) */
    mov  x1, #0x705
    orr  x1, x1, #0x40000000
    str  x1, [x0, #8]

    /* MAIR_EL1: Attr0 = 0x00 (Device-nGnRnE), Attr1 = 0xFF (Normal WBWA) */
    mov  x1, #0xFF00
    msr  mair_el1, x1

    /* TCR_EL1: T0SZ=25, IRGN0=1, ORGN0=1, SH0=3, TG0=0 (4K), EPD1=1, IPS=2 (40-bit PA) */
    movz x1, #0x3519
    movk x1, #0x0080, lsl #16
    movk x1, #0x0002, lsl #32
    msr  tcr_el1, x1

    msr  ttbr0_el1, x0
    dsb  sy
    isb
    tlbi vmalle1
    dsb  sy
    isb

    /* Enable MMU + D-cache + I-cache, clear SCTLR_EL1.A so unaligned Normal accesses work */
    mrs  x1, sctlr_el1
    orr  x1, x1, #(1 << 0)      /* M */
    orr  x1, x1, #(1 << 2)      /* C */
    orr  x1, x1, #(1 << 12)     /* I */
    bic  x1, x1, #(1 << 1)      /* ~A */
    msr  sctlr_el1, x1
    isb

    /* Set up 16-byte aligned stack and call C harness */
    adrp x0, arm64_stack_top
    add  x0, x0, :lo12:arm64_stack_top
    and  sp, x0, #-16
    mov  x29, #0
    mov  x30, #0

    bl   qemu_arm64_test_main

    /* Exit QEMU via A64 semihosting SYS_EXIT (0x18) with { ADP_Stopped_ApplicationExit, rc } */
    sxtw x2, w0
    adrp x1, semihost_exit_args
    add  x1, x1, :lo12:semihost_exit_args
    movz x3, #0x0026
    movk x3, #0x0002, lsl #16   /* 0x20026 = ADP_Stopped_ApplicationExit */
    str  x3, [x1, #0]
    str  x2, [x1, #8]
    mov  w0, #0x18              /* SYS_EXIT */
    hlt  #0xf000
4:
    wfi
    b    4b

.section .bss
.align 12
arm64_l1_pt:
    .space 4096
.align 4
semihost_exit_args:
    .space 16
.align 4
arm64_stack:
    .space 131072
arm64_stack_top:
