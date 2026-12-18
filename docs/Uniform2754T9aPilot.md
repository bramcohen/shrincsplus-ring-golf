# T9a merge pilot

Sources: the D1 working branch at d3de3ab60. Host: Linux (Ubuntu under WSL), 31 GiB, Lean v4.33.1 with the upstream checkout's Mathlib. Every build ran alone (0 other lean processes, at least 12 GiB available) under `systemd-run --scope -p MemoryMax=12G -p MemorySwapMax=0` with `lean -j1`, timed by `/usr/bin/time -f '%M %U %S %e'`. Peak is `%M` (max RSS, including mmapped oleans). CPU is user plus sys.

## Result

| Merge | Parts | Merged peak | Max part peak | Sum of part peaks | ratio vs max | ratio vs sum | Merged CPU | Sum of part CPU | CPU ratio |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| B: OrdinaryHistory batch | 50 | **7.160 GiB** | 6.927 GiB | 345.45 GiB | **1.034** | 0.021 | **21.66 s** | 189.30 s | 0.114 |
| A: PairedLowRun `Run28B4` + X0..X8 | 9 | not built here | | | | | | | |

**Merge B passes all three acceptance checks:**
- It builds, with no statement or axiom change.
- Its CPU is 0.11 times the parts' sum, well under the 1.1 limit. Each part spends about 3.8 s loading Mathlib and the closure, and the merged module pays that cost once.
- Its peak is 7.16 GiB, under the 11 GiB limit.

Memory does not add up. The merged module grows 0.233 GiB above the largest part, about 4.7 MiB per part.

**Merge A was not measured.** Its dependency closure does not fit under the 12 GiB cap on this host (see "Merge A" below). The merged source and the build script are ready for the primary.

## Declarations and axioms (Merge B)

- **Text.** Each part's text, minus its import lines, appears in the merged file byte for byte, wrapped in `section` ... `end`. `merge.py` re-splits the merged file and asserts this.
- **Olean.** `T9aDump.lean` lists every constant in the 50 part oleans and in the merged olean. For each one it records the kind, the name with private prefixes normalised, a hash of the type and the axiom closure.
  - All **315 user-facing declarations** match exactly in name, type hash and axioms: 168 theorems, 130 defs, 5 inductives, 7 constructors and 5 recursors.
  - The parts have 240 auxiliary constants and the merged module has 215. These are only compiler-generated `match_N`, `.splitter`, `_proof_N`, `_simp_N`, `eq_N` and `eq_def`. Inside one module Lean reuses identical matchers and numbers the aux lemmas per module, so, for example, `timedPair.match_1` is not regenerated after `bucketPair.match_1`. No user-written declaration is affected.
- **Axioms.** Across all constants the only axioms are `propext`, `Quot.sound` and `Classical.choice`. `#print axioms` gives identical output against the parts and against the merged module for `…Witness.Repeated.ordinaryCut`, `…Triple.Seam.Assignment.priceEarly`, `…History2754Arrival.err27` and `…Ordinary2754.cheapPooled`. Each shows `[propext, Classical.choice, Quot.sound]`.

## Merge B parts (chosen by `gg_merge.py --pick OrdinaryHistory 50 --have <olean list>`)

The selection is a convex set in the import graph: no outside module both depends on the set and is depended on by it. It is grown greedily in topological order from `OrdinaryHistoryAgeCut`, and every import from outside the set already exists as an olean. The merged module keeps 9 imports from outside the set.

| Part (`Uniform2754OrdinaryHistory…`) | Peak GiB (here) | CPU s (here) | CSV peak_gib_linux | CSV cpu_s |
|---|---:|---:|---:|---:|
| AgeCut | 6.925 | 4.36 | 6.703 | 9.677 |
| ArrivalAll | 6.906 | 3.48 | 6.672 | 7.469 |
| ArrivalExit | 6.916 | 5.37 | 6.686 | 8.63 |
| ArrivalLast | 6.914 | 3.52 | 6.681 | 8.125 |
| ArrivalPlain | 6.927 | 3.83 | 6.704 | 8.173 |
| ArrivalWhole | 6.905 | 3.63 | 6.675 | 7.193 |
| Bucket | 6.918 | 4.17 | 6.693 | 8.094 |
| BucketRate | 6.904 | 3.64 | 6.678 | 8.316 |
| BucketRestricted | 6.902 | 3.46 | 6.668 | 7.332 |
| BucketWhole | 6.914 | 4.30 | 6.683 | 7.416 |
| Cluster | 6.910 | 4.11 | 6.689 | 8.338 |
| Omit | 6.923 | 4.05 | 6.696 | 7.677 |
| Overlap | 6.910 | 4.12 | 6.686 | 11.761 |
| PremiumExit | 6.920 | 4.62 | 6.689 | 8.095 |
| PremiumPlain | 6.925 | 4.06 | 6.699 | 7.998 |
| PremiumWhole | 6.910 | 3.81 | 6.68 | 8.031 |
| ProbeOwnerCensus | 6.911 | 3.43 | 6.683 | 8.297 |
| ProbeOwnerCount | 6.900 | 3.25 | 6.667 | 10.568 |
| ProbeOwnerFiber | 6.903 | 3.47 | 6.672 | 8.763 |
| ProbeOwnerGroups | 6.904 | 3.31 | 6.671 | 11.368 |
| ProbeOwnerJoint | 6.900 | 3.52 | 6.669 | 10.942 |
| ProbeOwnerLayout | 6.903 | 3.86 | 6.679 | 9.279 |
| ProbeOwnerSupport | 6.907 | 3.58 | 6.678 | 11.825 |
| ProbePickAgainst | 6.904 | 3.66 | 6.674 | 6.979 |
| ProbePickBoth | 6.904 | 3.38 | 6.673 | 7.172 |
| ProbePickChunks | 6.903 | 3.47 | 6.67 | 7.527 |
| ProbePickCombine | 6.906 | 3.79 | 6.676 | 8.298 |
| ProbePickCompile | 6.904 | 3.29 | 6.672 | 7.09 |
| ProbePickCount | 6.909 | 3.88 | 6.688 | 10.31 |
| ProbePickDraw | 6.902 | 3.76 | 6.669 | 7.959 |
| ProbePickFirst | 6.902 | 3.47 | 6.673 | 7.337 |
| ProbePickJoin | 6.904 | 3.71 | 6.679 | 9.921 |
| ProbePickMenus | 6.907 | 4.32 | 6.681 | 9.294 |
| ProbePickOne | 6.901 | 3.22 | 6.673 | 8.05 |
| ProbePickPair | 6.906 | 4.04 | 6.671 | 7.661 |
| ProbePickPolicy | 6.910 | 3.74 | 6.685 | 8.511 |
| ProbePickRemain | 6.904 | 3.35 | 6.672 | 9.303 |
| ProbePickRoles | 6.904 | 3.55 | 6.671 | 7.586 |
| ProbePickScheme | 6.910 | 3.75 | 6.676 | 7.594 |
| ProbePickSlots | 6.905 | 3.55 | 6.682 | 8.422 |
| ProbePickSplit | 6.902 | 4.12 | 6.673 | 8.838 |
| ProbePickStages | 6.916 | 3.96 | 6.685 | 8.19 |
| ProbePickWords | 6.904 | 3.85 | 6.671 | 7.461 |
| Scalar | 6.916 | 3.72 | 6.682 | 7.425 |
| ScalarExit | 6.916 | 3.36 | 6.68 | 7.359 |
| ScalarMask | 6.925 | 5.05 | 6.694 | 8.051 |
| ScalarRow | 6.916 | 3.52 | 6.681 | 7.253 |
| Timed | 6.905 | 3.65 | 6.681 | 7.937 |
| TimedRate | 6.905 | 3.71 | 6.676 | 9.973 |
| TimedRestricted | 6.902 | 3.48 | 6.671 | 9.205 |
| **Sum / max** | **345.45 / 6.927** | **189.30** | 333.98 / 6.704 | 424.07 |

I built the parts here rather than taking them from the CSV, so that both sides use the same host, cap and dependency oleans. The CSV `peak_gib_linux` is a Darwin peak times a calibration factor, not a Linux measurement. For this batch it is a steady 0.23 GiB below the local `%M`. The CSV CPU is about 2.2 times the local `-j1` CPU.

## Merge A: what is missing on this host

`Uniform2754T9aMergeA.lean` is built: `Run28B4` followed by X0, X1, X2, X4, X5, X6, X7 and X8. There is no X3 in the tree. Its 4 outside imports are `PairedLowProfile28B7`, `PairedLowDigitTest`, `PairedLowTrim` and `PairedLowRun28B5`. No PairedLowRun olean exists on the host.

The closure of `Run28B4` has 98 modules. **81 of them have no olean** in the local build directory; they are listed in `t9a/runA_missing.txt`. The CSV gives them 1,567 CPU s and a 7.55 GiB peak, but the 12 GiB cap does not hold here:
- `Alias29ContactsPairGatherPool51` (CSV: 5.91 GiB): at `-j4` it was OOM-killed at 12 GiB. At `-j1` it finished with `%M` 12.52 GiB, the cgroup peak at the 12G limit and 135.7 CPU s.
- `Alias29ContactsPairGatherPool50` (CSV: 6.35 GiB): at `-j1` it was OOM-killed by the cgroup (anon-rss 12.54 GiB) after 130 s.
- I did not try the other 79 modules. They include `Pool42Back`, `Pool43`, `Pool44` and `Pool40`, which have higher CSV peaks than `Pool50` (6.50 to 7.55 GiB).

The same OOM happened twice, so per the instructions I did not force the build. Separately, these `Pool*` modules already break the T9 limit of 11 GiB per module on Linux: their CSV peaks understate the real ones by about a factor of 2.

**For the primary:** `CHECKOUT=… UP=… HAVE=<a .build with the Pool oleans> T9A_ONLY=A bash t9a/run.sh`. If `HAVE` lacks them, add `T9A_DEP_CAP=20G`; that raises the cap for dependency builds only. Stamps are checked as in `build.py`. Parts and the merged module are always measured at `-j1` under 12G, and `t9a_report.py` prints the same table.

## Planned T9 file counts (`gg_merge.py`, new options `--pick`, `--mem-ratio`, `--mem-alpha`)

The memory model is: chunk peak = family base + largest increment + alpha × (other increments). Increments are taken from the CSV peaks over the family minimum. Chunks are packed greedily, with each chunk at most 11 GiB, 1,800 CPU s and 6 MiB, and modules above 11 GiB stay alone. With alpha 0 the model reduces to the "Ideal" column; with alpha 1 it is the pessimistic "adds up fully" case.

| Model | alpha | I2 final | Union |
|---|---:|---:|---:|
| Ideal (CPU/bytes only, existing estimate) | – | 70 | 193 |
| alpha 0 (memory ignored, modules over 11 GiB alone) | 0 | 122 | 588 |
| **Measured ratio: `--mem-ratio 1.034 --mem-parts t9a/mergeB_parts.txt`** | **0.028** | **216** | **922** |
| Conservative: alpha from local increments (0.233 GiB growth over 0.42 GiB of other local increments) | 0.552 | 1,489 | 4,100 |
| Adds up fully | 1 | 2,500 | 5,777 |

With the plan's method, the measured ratio 1.034 is at most 1.5, so T9 should be planned near "Ideal": **216 files for I2 final** (under 950) and **922 for the union**. The conservative row applies the local alpha to the CSV increments. Those increments are about 18 times larger per module than the local ones for these same parts, so that row overstates growth. I show it as a bound.

**Caveats:**
- B is a light, Mathlib-load-dominated family. The kernel-heavy `decide +kernel` families (PairedLowRun, RimArithmetic) are the ones where B1 saw memory retained. Merge A on the primary is the check for those.
- The CSV understates the Linux peaks of the `Pool*` modules, so the "over 11 GiB stay alone" rule is also undercounted.

## Row for `gate_generators.csv` (not committed)

`family,parts,merged_peak_gib,max_part_peak_gib,sum_part_peaks_gib,merged_cpu_s,sum_part_cpu_s`
`OrdinaryHistory,50,7.160,6.927,345.449,21.66,189.30`
`PairedLowRun Run28B4+X,9,,,,,` (pending; closure not buildable under 12 GiB here)

## Files

Files of the pilot:
- `t9a/src/`
  - `Uniform2754T9aMergeA.lean` and `Uniform2754T9aMergeB.lean`, with `.order` files.
  - `T9aDump.lean`, the declaration and axiom dump.
  - `T9aAxiomsA.lean` and `T9aAxiomsB.lean`.
- Scripts in `t9a/`:
  - `merge.py`, the merger and byte check: `python merge.py SRC_DIR NAME PARTS_FILE OUT_DIR`.
  - `run.sh`, which is self-contained, together with `t9a_run.py`, the driver, and `t9a_report.py`.
  - `mergeA_parts.txt`, `mergeB_parts.txt` and `runA_missing.txt`.
- Results:
  - `t9a/results/`: `results.jsonl`, `summary.json`, the dump TSVs, the `#print axioms` outputs and the merged build log.
  - Logs of the Merge A dependency attempt: `t9a/run_A_attempt.log` and `t9a/results/pool50_oom.txt`.
- `formula/gg_merge.py` now has `--pick`, `--mem-ratio` with `--mem-parts`, and `--mem-alpha`. The original is saved as `t9a/gg_merge.orig.py`.
- Build outputs: a scratch directory with `deps/`, `parts/`, `merged/` and `logs/`. The existing build directory was not written.
