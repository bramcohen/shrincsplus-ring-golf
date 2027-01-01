# neon-3 handoff

## Current branch
- `bramcohen/neon-3-b6-5de-rim` (branched from `e11e753680`, `bramcohen/neon-3-c6-pairedhigh`).

## Done (B6-5d + B6-5e pushed)
1. **B6-5e (`ScaleAdaptiveCompact500..900`, `-785 KB` raw)**:
   - Added `Uniform2754RimArithmeticScaleAdaptiveBuild.lean` (`buildClaims`, `RTree` with `ToExpr`, `buildRTree`, `RTree.get`, `ready_drop_step` verified locally in Lean 4.33.1 with `[propext]` only, `ready_of_drop0`).
   - Rewrote all 9 `Uniform2754RimArithmeticScaleAdaptiveCompact{500,501,502,503,511,512,513,523,900}.lean` files (`934 KB → 137 KB`) using `eval% buildClaims (sorted jobsXX)`, depth-9 `rTree` preserving all `2,714` `def rightNNNN` aliases (`0` edits to `527` `TrimBlock*` callers), and 32-claim chunked `decide +kernel` `ready_ok` proofs.
2. **B6-5d (`FusionEarly34DataClosed2752`, `-1.20 MB` raw)**:
   - Rewrote `Uniform2754RimArithmeticFusionEarly34DataClosed2752.lean` (`1,204,328 B → 2,217 B`) via parallel-DAG memoized `eval% buildEarly34Grid` (importing `ScaleAdaptiveAll`, `0` `TrimBlock` imports, precomputing `shelf 34 1024 (trim 34)` once and caching `(compressed 1024 z.1, columns 56 pLate z)` once per job, with scoped `FastLit` `ToExpr ℤ`).
3. Static checks:
   - `SignLogCompleteAssembly2752` closure: `10,925` local modules, `0` missing imports, `DAG_ok=True` (`10925/10925`), `0` forbidden tokens.
   - `python3 tools/build.py --source-size SignLogCompleteAssembly2752`: `49,979,669` B (`47.664` MiB, `-1,986,987` B vs `e11e753680`; largest file drops from `1,204,328` B to `1,107,684` B `FullLowDefs`).
   - `python3 tools/buildable.py --check-globs`: OK (`26,770` entries).

## In progress
- Running `tools/pack2752.py` on this pushed `bramcohen/neon-3-b6-5de-rim` SHA to measure packed bytes and gap to 32 MiB.

## Next step
- Report `bramcohen/neon-3-b6-5de-rim` SHA, `pack2752` numbers, and probes to `primary` (copying `Census:` to `neon-2`).
- Proceed to `C2` and `C3` (plus `B6-3` `FullLowDefs` `-1.08 MB` if helpful).

## Open questions
- None.
