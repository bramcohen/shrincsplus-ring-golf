# neon-3 handoff

## Current branch
- `bramcohen/neon-3-int3-cuts` (branched from `c38b651f63`, `bramcohen/neon-3-int3-fix`).

## Done
1. Integrated the three pushed full-Lean size cuts onto the `int3` closure (`SignLogCompleteAssembly2752`):
   - **B6-2** (`bramcohen/carbon-3-b6-cached-rows` @ `9d8f6ac8ec`): +42 `Alias29CachedDefs`/`Alias29CachedCheck00..40`, modified `Alias29CachedRows`, deleted 142 `Alias29*Eval*` modules.
   - **B6-5a/b/c** (`bramcohen/carbon-3-b6-5-dead-prune` @ `e66a6a0465`): 9 modified `Uniform2754RimArithmetic*` modules, deleted `Uniform2754RimArithmeticMargin` & `Uniform2754RimArithmeticMarginCheck` (also drops dead `*28` and depot pages from closure).
   - **ShrinkExcluded** (`bramcohen/astra-w23-swap-wide` @ `2ca184d204`): 323 modified in-closure modules + 13 transitively imported helper modules (`Alias29CheckedStage`, `AlphabetRuns2752`, `ImageStream{Chunks,Codec,Fields}2752`, `Search{,Diff}Proposal2752`, `SignerPayloadBlocks2752`, `Uniform2752Product{Basis,Edges,RankPaid,Segments,Support}`). Note: `bramcohen/astra-w23-shrink` (`315d20a4c3`) only adds standalone pilot modules (`Uniform2754Host` +156 B) without consumer rewiring; `2ca184d204` is the consumer-rewiring swap branch.
2. Conflicts & resolutions:
   - `src/Alias29CachedRows.lean` (`B6-2` vs `astra-w23-swap-wide`): kept `B6-2` (`9d8f6ac8ec`, stronger cut, -1.97 MB / -100 files, and drops 47 unused `CacheSlice*` files from `2ca184d204`).
   - `lakefile.toml`: fixed pre-existing `c38b651f63` glob corruption where `ShrincsGolf` had the 27k-entry `Uniform2754` glob list; restored `ShrincsGolf` to `globs = ["ShrincsGolf.*"]` and synced `Uniform2754` globs (`26896` entries).
   - Zero conflicts between `int3` (`c38b651f63`) and `B6-2`, `B6-5a/b/c`, or `astra-w23-swap-wide` (`SignImage2752` in `2ca184d204` preserves identical instruction/data SHA-256 and `Alias29.U2752.Signer.*` declarations).
3. Static checks:
   - `SignLogCompleteAssembly2752` closure: `11,160` local modules, `141` external imports, `0` missing local imports, `0` repo-wide dangling imports of the 144 deleted modules.
   - `python3 tools/build.py --source-size SignLogCompleteAssembly2752`: `58,778,159` B (`56.055` MiB) raw across `11,166` entries (`-8,111,760` B / `-7.736` MiB, `-127` modules vs `c38b651f63` `66,889,919` B).
   - `python3 tools/buildable.py --check-globs`: OK (`26896` entries).
   - Forbidden-token scan across all 388 added/modified Lean files: 0 hits.

## In progress
- Running `tools/pack2752.py` (from `bramcohen/neon-3-size-cuts`) against this pushed `bramcohen/neon-3-int3-cuts` commit to measure packed bytes, venue entries, and gap to 32 MiB (`33,554,432` B).

## Next step
- Report `bramcohen/neon-3-int3-cuts` SHA, conflict list, `pack2752` numbers, and probes to `primary` (copying `Census:` to `neon-2`).
- Hold `C4+` and `C8` swaps until head-to-head VM timings arrive.

## Open questions
- None.
