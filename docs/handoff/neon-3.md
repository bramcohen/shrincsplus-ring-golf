# neon-3 handoff

## Current branch
- `bramcohen/neon-3-c1-product` (branched from `906c04f8b9`, `bramcohen/neon-3-int3-cuts`).

## Done (Stage 1 pushed)
1. **Part 0** (retire 7 unchosen Product cells `6_16, 7_16, 8_16, 9_32, 10_32, 11_32, 26_32` from `int3` closure):
   - Edited `ModelCongr`, `CellsAll`, `ScalarCellsA..E`, `ScalarAllV2`, `RootCostV2`, `RootCostV2N`, `RootCostV3`, `RootCostV3N`, `RootCostV5N` (`-109` closure files, `-1.75 MB`).
2. **C1a + C1c + fastRank (`C1b.2`)** across all 33 chosen Product cells (`u=16` `q=9..27`, `u=32` `q=12..25`):
   - Added `Uniform2752FinalPProductC1cProto.lean` (from `b056137c09` + `buildContractBank_congr_j4`, `checkContractMeta_congr_j4`).
   - Generated 19 shared `Uniform2752FinalPProductGBankQ{9..27}Guard.lean` modules (`kdGuardBank` + `guardBank_wf76_and_ok`).
   - Shared `rad` (`j ≥ 4`) and `bank5..bank11` on all 14 `u = 32` `Defs.lean` files; reused `Cell{q}_16.cBank_4`/`cBank_4_eq`/`cMeta_ok_4` on all 14 `u = 32` `StepC1.lean` files; deleted 98 `u = 32` `StepC..F` files, 33 `StepG` files, and 19 `u = 16` `StepF1` files (`-150` files deleted).
   - Rewrote all remaining 33-cell `StepA`, `StepB1`, `StepB2`, `StepC1..F`, and `Data` modules to use `contractLeafFast` + `buildContractBankFast_eq` + `checkedStepBank_wf_and_step`.
3. Static checks on Stage 1:
   - `SignLogCompleteAssembly2752` closure: `10,921` local modules, `141` external imports, `0` missing local imports, `0` repo-wide dangling imports.
   - `python3 tools/build.py --source-size SignLogCompleteAssembly2752`: `55,574,560` B (`52.999` MiB, `-3,203,599` B / `-3.055` MiB, `-239` modules vs `906c04f8b9`).
   - `python3 tools/buildable.py --check-globs`: OK (`26,766` entries).
   - Forbidden-token scan across all 326 added/modified Lean files: 0 hits.

## In progress (Stage 2)
- Implementing `C1b.1` (51-lane `cBank_3` with `checkCore3Top`, deleting 99 `StepB1b/B2a/B2` files, `-783 KB`) and `C1e` (`ScalarCMat` + `eval%` `valTBank`/`radBank` eliminating `-3.95 MB` of `rawRad` + `valT` literals).

## Next step
- Finish Stage 2, push `bramcohen/neon-3-c1-product`, run `tools/pack2752.py` to measure the new packed gap to 32 MiB, and report SHA + `pack2752` numbers + probes to `primary` (copying `Census:` to `neon-2`).

## Open questions
- None.
