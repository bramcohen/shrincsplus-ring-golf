# neon-3 handoff

## Current branch
- `bramcohen/neon-3-c1-product` (branched from `906c04f8b9`, `bramcohen/neon-3-int3-cuts`).

## Done (Stage 1 + Stage 2 pushed)
1. **Stage 1 (`74de474b1f`)**:
   - **Part 0**: retired 7 unchosen Product cells (`6_16, 7_16, 8_16, 9_32, 10_32, 11_32, 26_32`) from `int3` closure (`-109` closure files, `-1.75 MB`).
   - **C1a + C1c + fastRank (`C1b.2`)** across all 33 chosen cells (`u=16` `q=9..27`, `u=32` `q=12..25`): added `Uniform2752FinalPProductC1cProto.lean` + 19 shared `GBankQ{9..27}Guard.lean`; shared `rad` (`j≥4`), `bank5..11`, and `cBank_4` across 14 `u=32` loads; deleted 150 obsolete `Step*` files (`33 StepG` + `98 u=32 StepC..F` + `19 u=16 StepF1`).
2. **Stage 2 (`C1e` scalar `valT` + `rad` synthesis)**:
   - Added pure computable `Uniform2752FinalPProductScalarCMat.lean` (`selDiag`, `stackStepRow`, `stackAllRows`, `buildValTBank`, `buildRadBankFromValT`, `buildRadBankLowFromValT`).
   - Replaced all `rawRad` hex tables across 33 `Cell*Defs.lean` files and all `valT` hex trees across 33 `ProductScalar*Cuts2752*.lean` files with `eval% buildValTBank` / `eval% buildRadBankFromValT` / `abbrev valT_* := Cell*.valT_*`.
   - Zero new proofs/tactics added in Stage 2; all existing `checkCellScalar` / `fullRadius` / `scalarRootBound` theorems remain unchanged.
3. Static checks:
   - `SignLogCompleteAssembly2752` closure: `10,922` local modules, `0` missing local imports, `DAG_ok=True` (`10922/10922`), `0` repo-wide dangling imports.
   - `python3 tools/build.py --source-size SignLogCompleteAssembly2752`: `51,877,053` B (`49.474` MiB) across `10,928` entries (`-6,901,106` B / `-6.581` MiB, `-238` modules vs `906c04f8b9` `58,778,159` B).
   - `python3 tools/buildable.py --check-globs`: OK (`26,767` entries).
   - Forbidden-token scan across all Stage 1 + Stage 2 Lean files: 0 hits.

## In progress
- Running `tools/pack2752.py` (from `bramcohen/neon-3-size-cuts`) against this pushed `bramcohen/neon-3-c1-product` SHA to measure packed bytes, venue entries, and gap to 32 MiB.

## Next step
- Report SHA, `pack2752` numbers, and probes to `primary` (copying `Census:` to `neon-2`), then wait for next assignment (or `C1b.1` / `C1d` if needed).

## Open questions
- None.
