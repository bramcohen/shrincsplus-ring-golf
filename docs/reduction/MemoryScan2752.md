# MemoryScan2752: estimated Linux peak per module

Closure of `SignLogCompleteAssembly2752` at `629c5ed02a` (source identical to `46692781bd` apart from one doc comment): 10,902 modules found under `src/` (Load15..21 Stage* skipped, 10,824 scored).
Script: `tools/memscan/estimator.py` (plus `closure.py`, `triage.py`, `make_report.py`). Everything below comes from repo data only.

## Method
- Estimated peak = load size of the imports + 20 MB x kernel seconds.
- Load size: fitted from transitive import source bytes against the lowest recorded peaks in `build_timings.csv` (load-dominated modules): `1223 + 1444*ln(1 + MiB)` MiB.
- Kernel seconds: `wall_s` from `build_timings.csv` where a row exists (1,624 modules). Otherwise a log-log fit on a static heaviness score (counts of `by_decide`, `decide`, `rfl`, `interval_cases`, raised `maxRecDepth`/`maxHeartbeats`, large literals).
- Every row is scored from the current source. The 8 Linux figures in `LinuxMemory2752.md` were measured before C6 (`e11e753680`, rewrote all 24 theorem bodies of the PairedHighStep modules) and C3 (replaced the `Alias29Check07..28` files with `Alias29CheckFast`), so they are NOT used as estimates. They are shown in the basis column as stale, and the same-letter / same-shape siblings of those modules are marked the same way.

## Caveats
- Source size does not predict danger: the 8 measured heavy modules have 1-4 KiB sources and no timing row. Modules marked `source-only` are the weakest estimates.
- Rows marked stale have no post-C6/C3 measurement yet; their current-source estimate comes only from the static fit and is weak. Real post-C6 peaks for Step9, StepU64 and PairedHighComplete are queued (memsplit3).

## Result
- Above 11 GiB (per-module target: lake builds 2 modules at once under the 24 GiB venue cap): 4 modules, of which 0 above 20 GiB. Imports alone above 12 GiB: none (largest import load 6.6 GiB).


### Above 20 GiB

| module | est GiB | basis |
|---|---|---|

### Rows whose evidence is pre-C6/C3 (stale): 99 modules

These have, or sit next to, a Linux measurement taken on the old sources. Those figures were: Step9 38.0, StepU64 26.1, Alias29Check28B 23.3, 28C 20.7, 28D 16.6, 10B 16.6, 28E 16.4, 15B 16.3 GiB. All eight were above 11 GiB before C6/C3, so against the 11 GiB target every one of the 99 stale rows stays open until a post-C6/C3 Linux peak exists. Current-source estimate for the first 12 by old evidence:

| module | current-source est GiB | basis |
|---|---|---|
| Uniform2754PairedHighStep9 | 5.1 | current-source fit; pre-C6/C3 measured 38.0 GiB (stale) |
| Uniform2754PairedHighStep8 | 5.1 | current-source fit; same shape as Step9 measured pre-C6 at 38.0 GiB (stale) |
| Uniform2754PairedHighStep7 | 5.1 | current-source fit; same shape as Step9 measured pre-C6 at 38.0 GiB (stale) |
| Uniform2754PairedHighStep6 | 5.1 | current-source fit; same shape as Step9 measured pre-C6 at 38.0 GiB (stale) |
| Uniform2754PairedHighStep5 | 5.1 | current-source fit; same shape as Step9 measured pre-C6 at 38.0 GiB (stale) |
| Uniform2754PairedHighStep4 | 5.1 | current-source fit; same shape as Step9 measured pre-C6 at 38.0 GiB (stale) |
| Uniform2754PairedHighStep3 | 5.1 | current-source fit; same shape as Step9 measured pre-C6 at 38.0 GiB (stale) |
| Uniform2754PairedHighStep2 | 5.1 | current-source fit; same shape as Step9 measured pre-C6 at 38.0 GiB (stale) |
| Uniform2754PairedHighStepU16 | 5.1 | current-source fit; same shape as StepU64 measured pre-C6 at 26.1 GiB (stale) |
| Uniform2754PairedHighStepU32 | 5.1 | current-source fit; same shape as StepU64 measured pre-C6 at 26.1 GiB (stale) |
| Uniform2754PairedHighStepU64 | 5.1 | current-source fit; pre-C6/C3 measured 26.1 GiB (stale) |
| Alias29Check10E | 2.7 | current-source fit; same-letter sibling(s) measured pre-C6/C3 at 16.4 GiB (stale) |

### Between 11 and 20 GiB

| module | est GiB | load GiB | kernel s | basis |
|---|---|---|---|---|
| ReserveStep | 15.4 | 2.7 | 655 | timing |
| ReserveCompare | 15.3 | 2.7 | 650 | timing |
| FlowFixed | 15.2 | 2.7 | 641 | timing |
| LatestWide | 15.2 | 2.3 | 658 | timing |

### Near the 11 GiB threshold (8 to 11 GiB, current-source estimate)

| module | est GiB | basis |
|---|---|---|
| Alias29PinFlexEntry | 10.6 | timing |
| Alias29ContactsTarget | 8.2 | timing |

### Unmeasured, worth measuring (source-only, top 25 by estimate)

| module | est GiB | static score |
|---|---|---|
| SignLogCompleteAssembly2752 | 7.9 | 32 |
| SignLogOwnerPhysicalRows2752 | 7.9 | 26 |
| SignLogOwnerComplete2752 | 7.9 | 21 |
| SignLogS11Owner2752 | 7.8 | 21 |
| SignLogS11Complete2752 | 7.8 | 22 |
| SecurityClose2752 | 7.4 | 16 |
| Uniform2752FinalAssembly2752 | 7.3 | 5 |
| SignLogComplete2752 | 7.2 | 2 |
| Uniform2752FinalPProductRankSlicesAll | 7.2 | 7 |
| Uniform2752SecurityInputsNarrow | 7.2 | 8 |
| Uniform2752ColumnsTBoundsCells | 7.0 | 1743 |
| Uniform2754ChainRadiusProofJointOwnerFlag22 | 6.9 | 263 |
| Uniform2754ChainRadiusProofJointOwnerBookMenu | 6.9 | 256 |
| SignLogA5SignPick2752 | 6.9 | 200 |
| Uniform2754ChainRadiusProofJointHighScaleProof22 | 6.9 | 271 |
| SignLogA5SignDown2752 | 6.9 | 166 |
| Uniform2754ChainRadiusProofJointRoll22 | 6.9 | 278 |
| Uniform2752RetainBridge | 6.9 | 143 |
| Uniform2754ChainRadiusProofJointPacked22Small | 6.9 | 1000 |
| Uniform2754ChainRadiusProofJointPacked22Big | 6.9 | 1000 |
| SignLogA5SignSeek2752 | 6.8 | 135 |
| Uniform2754ChainRadiusProofJointNeck22Proof | 6.8 | 832 |
| Uniform2752ReaderPhysical | 6.8 | 42 |
| Uniform2754ChainRadiusProofJointWide22 | 6.8 | 176 |
| Uniform2752RetainAssembly | 6.8 | 56 |
