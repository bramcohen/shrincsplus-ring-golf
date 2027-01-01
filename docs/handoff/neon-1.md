# Handoff — `neon-1`

Updated: 2027-01-01T08:58Z

## Completed & Pushed Branches
1. **`Low.joint` (`6.2.2.10`–`6.2.2.11`, M1–M3 & M9–M12)**:
   - Branch: `bramcohen/neon-1-joint-prefix` @ `d40fad05eddbecbe4365b8b5a6577b4e5732b040` (base `40a0e93077`).
   - Concrete witnesses added per `carbon-2` audit: M3 (`ordinalRank`, `movedLatestOn`, `fiveRoleSeeded`, `concretePhysicalSpec`), M9 (`OuterKey`, `OccurrenceFiber`, `concreteEnc`, `concreteRecover`, `concreteEncoder`), M10 (`chronoIntervals`, `turnIntervals`, `splitAll_centers_iff`, `concreteGroupVectors`, `concreteGroupMean`), M11–M12 (`columnBoundOfStaged`, `darkAndProductOfStaged` leaving only `opus-b1`'s M8 `stagedTotal` open).
   - Probes: `Uniform2752InteriorJointHistoryPrefix`, `Uniform2752InteriorJointProductProof`.
   - Coordinated with `opus-b1` via relay on M1/M3 `d` and `rank` interface.

2. **`Heavy.finalDate` (`3.4`, all 408 cells closed under `C5+.3`)**:
   - Branch: `bramcohen/neon-1-heavy-finaldate` @ `cf3a52a4684e20488ab007c3beff30f68da32692` (base `aa5d12e5ad` merged with `8b0dacbaa7`).
   - `HeavyFinalEval2752`, `HeavyFinalWeights2752` (all 51 `W k n` + `cut`), `HeavyFinalSlabs0..2` (17 hoisted `decide +kernel` load slabs), `HeavyFinalDate2752` (`finalDate_closed` at exact `FinalAssembly2752.lean:46` type).
   - Queued in full VM build (`HeavyFinalCell2_45_43`, `HeavyFinalDate2752`).

3. **`HeavyRetainedFast2752` (`C5 + C5+`) audit**:
   - Audited `bramcohen/carbon-1-heavy-retained-fast` @ `580829477c`; approved on (a), (b), (c) and adopted.

## In Progress — `bramcohen/neon-1-heavy-s1b` (S1b `3.2` + `3.3`, all 51 cells `q = 29..45`)
- **Already pushed (`9705df55e9`)**:
  - `C5+.1a`: `Uniform2752RetainedFrontWalkFast.lean` (168-slot `Array Nat` `partialArr` + `partialArr_eq`, eliminating `partialW 320` & `safeRate`).
  - `C5+.1b`: `Uniform2752RetainedFrontUniversalMenus.lean`, `Uniform2752RetainedFrontUnivMenuShard0..2.lean`, `Uniform2752RetainedFrontUnivMenuAll.lean` (`85 → 3` `q`-independent shards).
- **Written locally (about to push once generator finishes)**:
  - Fixed `Raw.block` overflow discovered across `q = 29..45` (`max_block = 159 > 127` at `q = 45`, `> 120` already at `q = 29`, `max_guard = 242 < 256`): bumped `doubled` in `Uniform2752RetainedRankPacking.lean` from `120 → 255` (`2 * ∑ 255^m * cap m < 2^322`, ratio `0.641`, backward compatible with `(1, 29)`), added 8-bit `block8`/`tariff8`/`Valid8` in `Uniform2752S1bRankPacking.lean` + `Uniform2752S1bWire.lean`, 32-bit block dict stride in `Uniform2752S1bCheck.lean`.
  - Added `Uniform2752S1bCheckFast.lean` (`CheckFrontFast`, `CheckSelFast`, `CheckTransFast`, `CheckConcreteFast`, 4 hoisted `decide +kernel` decls/load).
  - Running `generators/s1b_c5_slabs_2752.py --qs 29..45 --workers 8 --write` (`task-1544`) to emit all `17 × 2 = 34` slab files (`Uniform2752S1bLoad29..45{Data,}.lean`) + `Uniform2752S1bAll.lean` (`firstRetained_closed`, `middleRetained_closed`).

## Next Steps
1. When `task-1544` completes, remove the superseded old 47-file `Q30` layout (keeping `Uniform2752S1bQ30Ready.lean` pointed at `Load30` or retiring cleanly), sync `lakefile.toml` with `tools/build.py --lake-globs`, verify `tools/buildable.py --check-globs`, commit, and push `bramcohen/neon-1-heavy-s1b`.
2. Report branch + SHA + probes (`Uniform2752S1bLoad30`, `Uniform2752S1bAll`) to `primary`.
3. Wait for VM feedback on `heavy-s1b`, `heavy-finaldate`, and `joint-prefix`; fix any VM failures FIRST (standing priority).

## Open Questions
- Awaiting VM build results/timings for: `joint-prefix` (`d40fad05ed`), `heavy-finaldate` (`cf3a52a468`), and `heavy-s1b` (once `C5+.2` push lands).
