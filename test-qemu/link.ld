/* SPDX-License-Identifier: AGPL-3.0-or-later */
/* Freestanding ELF64 PVH linker script for lean-silicon QEMU tests */
ENTRY(_start32)

PHDRS {
  text PT_LOAD FLAGS(5);
  data PT_LOAD FLAGS(6);
  note PT_NOTE FLAGS(4);
}

SECTIONS {
  . = 0x100000;

  .note.pvh : ALIGN(4) {
    *(.note.pvh)
  } :text :note

  .text : ALIGN(16) {
    *(.text.boot)
    *(.text .text.*)
  } :text

  .rodata : ALIGN(16) {
    *(.rodata .rodata.*)
  } :text

  . = ALIGN(4096);

  .data : ALIGN(16) {
    *(.data .data.*)
  } :data

  .bss : ALIGN(16) {
    *(.bss .bss.*)
    *(COMMON)
  } :data

  /DISCARD/ : {
    *(.comment)
    *(.eh_frame)
    *(.note.GNU-stack)
  }
}
