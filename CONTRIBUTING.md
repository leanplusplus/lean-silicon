# Contributing to `lean-silicon`

`lean-silicon` is an AGPL-3.0-or-later, upstream-tracking native compiler backend for production Lean 4.

## AI-assisted contributions are explicitly welcome

We welcome AI-assisted code, proofs, issues, and pull requests. We do not police how a contributor drafted a patch; every contribution is judged solely by objective, reproducible verification gates:

1. **Kernel hygiene:** zero `sorry`, zero custom `axiom`s, zero `unsafe`/`partial`/`@[implemented_by]`/`@[extern]`/`native_decide` in verified modules. `#print axioms` on proved theorems must depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — plus `bv_decide` only where explicitly documented.
2. **Formal ISA & binary gates:** emitted machine code must pass Rattle `X86` / `arm64-semantics` / `riscv-zkvm` differential simulation, `lean-bincheck --strict` for `@[secret]` code, and real ELF64/Mach-O link & execution tests.
3. **License cleanliness:** all original code in this repository is licensed under GNU AGPL-3.0-or-later (`LICENSE`). Third-party vendored models (such as `vendor/x86/` from Anthropic Rattle, Apache-2.0) must keep their upstream license and notice files intact.
4. **Clean authorship:** keep git commits clean and human-accountable (no AI tool `Co-authored-by` trailers).
