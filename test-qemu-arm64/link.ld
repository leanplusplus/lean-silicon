/* SPDX-License-Identifier: AGPL-3.0-or-later */
/* Freestanding AArch64 ELF64 linker script for QEMU `-M virt` (`0x40100000` RAM load) */
ENTRY(_start)

SECTIONS {
  . = 0x40100000;

  .text : ALIGN(16) {
    *(.text.boot)
    *(.text .text.*)
  }

  .rodata : ALIGN(16) {
    *(.rodata .rodata.*)
  }

  . = ALIGN(4096);

  .data : ALIGN(16) {
    *(.data .data.*)
  }

  .bss : ALIGN(16) {
    __bss_start = .;
    *(.bss .bss.*)
    *(COMMON)
    . = ALIGN(16);
    __bss_end = .;
  }

  /DISCARD/ : {
    *(.comment)
    *(.eh_frame)
    *(.note.GNU-stack)
  }
}
