# Handoff: `neon-2`

## Done
- **R4 Decl-Tree Shaker (`bramcohen/neon-2-decl-shake`, branched from `origin/main`)**:
  - Implemented `tools/decl_shake.py` (Python `-I -B`, 4 GiB RLIMIT, never writes to `src/`):
    - Comment/string-aware Lean 4 top-level command parser (`--`, nested `/- ... -/`, strings, `mutual`, `structure` fields, `inductive` constructors, `set_option ... in`, `@[...]`).
    - Bitmask transitive-import reachability + BFS from specified root modules/declarations.
    - Elaboration-safety preservation: keeps all `instance`, `@[simp]`/`@[ext]`/`@[norm_cast]`/`@[coe]`/`@[reducible]`/`@[inline]`/`@[match_pattern]`/`deriving`, `notation`/`infix`/`prefix`/`syntax`/`macro`/`elab`, `attribute`/`export`, and all `decide +kernel` unfolding targets referenced in types/proofs; drops unreachable decls, diagnostics (`#print`/`#check`/`example`) in non-root modules, and empty modules (pruning their `import` lines).
  - Measured full `bramcohen/carbon-3-int3-signer` (`1e14956398`) closure from `SignLogCompleteAssembly2752` (`images2752_certificate_of_inputs`):
    - **Modules**: `11,280 → 10,580` (`-700`, `-6.2%`)
    - **Declarations**: `194,747 → 173,579` (`-21,168`, `-10.9%`)
    - **Bytes**: `66,859,732 → 53,704,785` (**saved `13,154,947` B = `13.15` MB / `12.55` MiB, `-19.7%`**)
    - **Elaboration-kept decls**: `1,937`; **Live `decide`/`+kernel` decls**: `87,276`
    - **Integrity**: `0` `ShrincsGolf.*` harness files touched; `0` broken internal imports across all `10,580` emitted modules.
  - Added unit tests `tools/test_decl_shake.py` and `docs/reduction/replay.toml` entry (`DeclShake2752`).

## In Progress / Next Step
- **(b) Linux VM build verification of the shaken packaging copy**: local macOS checkout has no `.lake` build cache, so send `bramcohen/neon-2-decl-shake` to `primary` for VM build verification of a shaken packaging copy on `1e14956398` (checking `images2752_certificate_of_inputs` builds with identical `#print axioms`).
- Standing by on relay inbox for VM build results on `c3q12`, `c3q28`, `low-rows-terminal` (`4a495fcaa1`), `reader-partial` (`cdb84ff76b`), and `IsolatedRunningReady2752` (`c4bec2d3ec`).

## Open Questions
- Whether `decl_shake.py` should also strip unused `open` / `variable` lines or collapse empty `namespace ... end` pairs inside surviving modules (could yield another ~0.5–1 MB before `minsyntax` + `ReaderPack41`).
- Whether `primary` wants a VM probe run directly on the shaken `SignLog` prototype family first or on the full shaken `1e14956398` tree.
