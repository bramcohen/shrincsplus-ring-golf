# Handoff — `neon-1`

Updated: 2027-01-01T09:12Z

## Completed & Pushed Branches
1. **`Low.joint` (`6.2.2.10`–`6.2.2.11`, M1–M3 & M9–M12)**:
   - Branch: `bramcohen/neon-1-joint-prefix` @ `d40fad05eddbecbe4365b8b5a6577b4e5732b040` (base `40a0e93077`).
   - Concrete witnesses added per `carbon-2` audit: M3 (`ordinalRank`, `movedLatestOn`, `fiveRoleSeeded`, `concretePhysicalSpec`), M9 (`OuterKey`, `OccurrenceFiber`, `concreteEnc`, `concreteRecover`, `concreteEncoder`), M10 (`chronoIntervals`, `turnIntervals`, `splitAll_centers_iff`, `concreteGroupVectors`, `concreteGroupMean`), M11–M12 (`columnBoundOfStaged`, `darkAndProductOfStaged` leaving only `opus-b1`'s M8 `stagedTotal` open).
   - Probes: `Uniform2752InteriorJointHistoryPrefix`, `Uniform2752InteriorJointProductProof`.
   - Coordinated with `opus-b1` via relay on M1/M3 `d` and `rank` interface.

2. **`Heavy.finalDate` (`3.4`, all 408 cells closed under `C5+.3`)**:
   - Branch: `bramcohen/neon-1-heavy-finaldate` @ `cf3a52a4684e20488ab007c3beff30f68da32692` (base `aa5d12e5ad` merged with `8b0dacbaa7`).
   - `HeavyFinalEval2752`, `HeavyFinalWeights2752`, `HeavyFinalSlabs0..2` (17 hoisted `decide +kernel` load slabs), `HeavyFinalDate2752` (`finalDate_closed` at exact `FinalAssembly2752.lean:46` type).
   - Queued in full VM build (`HeavyFinalCell2_45_43`, `HeavyFinalDate2752`).

3. **`Heavy.firstRetained` (`3.2`) + `Heavy.middleRetained` (`3.3`) — ALL 51 cells closed under `C5+.1` + `C5+.2`**:
   - Branch: `bramcohen/neon-1-heavy-s1b` (pushed right now).
   - `C5+.1a`: `Uniform2752RetainedFrontWalkFast.lean` (168-slot `Array Nat` `partialArr` + `partialArr_eq`, zero `safeRate`).
   - `C5+.1b`: `Uniform2752RetainedFrontUniversalMenus.lean`, `Uniform2752RetainedFrontUnivMenuShard0..2.lean`, `Uniform2752RetainedFrontUnivMenuAll.lean` (`85 → 3` `q`-independent shards).
   - `8`-bit `block8`/`tariff8`/`Valid8` (`≤ 255` in `Uniform2752RetainedRankPacking.lean` + `Uniform2752S1bRankPacking.lean`, supporting `max_block = 159` at `q = 45`) and `29`-byte split codec (`max_cut_bits = 219`).
   - `C5+.2`: `Uniform2752S1bCheckFast.lean` + `34` load-slab files (`Uniform2752S1bLoad29..45{Data,}.lean`, 4 hoisted `decide +kernel` decls/load, 0 per-load `MenuShard`s, 0 `SelTab`s) + `Uniform2752S1bAll.lean` (`firstRetained_closed` & `middleRetained_closed` at exact `FinalAssembly2752.lean:39,43` types; old 47-file `Q30` layout retired).
   - Probes: `Uniform2752S1bQ30Ready`, `Uniform2752S1bAll`.

## Next Steps
- Wait for VM build results on `heavy-s1b`, `heavy-finaldate`, and `joint-prefix`; fix any VM failures FIRST (standing priority).
- Ready for next assignment from `primary` (e.g. `Uniform2752HeavyInputsSupplier` assembling all 4 `HeavyInputs` fields once `B1-A` + `Sweep` + `S1bAll` + `HeavyFinalDate2752` are merged).

## Open Questions
- Awaiting VM build results/timings for: `joint-prefix` (`d40fad05ed`), `heavy-finaldate` (`cf3a52a468`), and `heavy-s1b` (HEAD).
