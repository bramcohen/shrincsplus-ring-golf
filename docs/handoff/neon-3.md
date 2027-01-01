# Handoff: `neon-3` (`bramcohen/neon-3-size-cuts`)

## Done (committed & pushed on `bramcohen/neon-3-size-cuts`)
- **R2 (`b993485a80`)**: `generators/ReaderPack41.py` `--no-instance-split` + `--hoist-options`. Live Lean 4.33.1 prototype on 197-module pure-Std family (`2,139,709` B raw): `9 → 4` packs (`-55.6%`), `2,147,305 → 2,134,448` B (`-12,857` B, `-65.3` B/mod), build `45.52s → 22.55s` (`2.02×` faster), `#print axioms` identical (`42` decls), zero `macro`/`syntax`/`elab`.
- **R1 (`3da51be0a9`)**: `generators/MinSyntaxR1.py` lexer-safe delimiter tightening + internal leaf-identifier alpha-renaming (preserving `·` bullet indentation, `#print axioms`, fields, constructors, syntax providers). Live Lean 4.33.1 prototype on 33-module pure-Std family (`93,322` B raw): delims-only `88,803` B (`-4.84%`, `206.31s`), full R1 `86,162` B (`-7,160` B, `-7.67%`, `140` symbols renamed, `181.20s` vs `308.79s` baseline), `#print axioms` identical (`21` decls), zero `macro`/`syntax`/`elab`.
- **R3 (this commit)**: `src/Base85Codec2752.lean` (`2,351` B, pure `Init`, 4 proved decode/round-trip lemmas, only standard axioms `[propext, Classical.choice, Quot.sound]`, zero `macro`/`syntax`/`elab`) + `generators/Base85PackR3.py`. Live Lean 4.33.1 prototype on `Alias29Alphabet.lean` (`5` giant hex literals `top`, `second`, `middle`, `last`, `guard`): `18,229 → 12,043` B (`-6,186` B, `-33.93%`), build `5.43s → 7.41s`, kernel equality check (`decide +kernel` on all 5 literals) passed in `3.30s` with only standard axioms.
- **Earlier branches pushed**: `bramcohen/neon-3-latefast-c41` (`1e78141699`), `c42` (`1d73db317f`), `c43` (`1aa321e3cd`), `bramcohen/neon-3-rankcert-fast` (`0dd3d75b97`), `bramcohen/neon-3-size-sheet` (`82fbb7191d`), `bramcohen/neon-3-fast-swap` (prepared, awaiting head-to-head timings).

## In Progress
- None (all three assigned reserve-cut prototypes R2, R1, R3 complete and verified).

## Next Steps
1. Await `primary` direction: either scale R1 (add project-namespace flattening) / compose R2+R1+R3 on a larger closure, execute `bramcohen/neon-3-fast-swap` once timings arrive, or fix any VM build issues on `C4+.1/.2/.3` / `C8`.

## Open Questions
- None blocking; awaiting VM build feedback on `C4+` / `C8` and next assignment from `primary`.
