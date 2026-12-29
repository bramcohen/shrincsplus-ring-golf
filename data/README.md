# Data files

Small inputs that the generators in `../generators/` read, or that the provenance comments of
modules in `../src/` cite. No Lean module reads any file at elaboration time: every table is
inlined in the `.lean` sources, so these files are only needed to regenerate or re-audit them.

## Generated sources for missing imports

At `bd398338`, all 123 names in [the clean-checkout allowlist](../tools/missing_imports.txt)
map to the following generators. The counts refer to names imported by tracked
sources, not the total number of generated files. The manifests include
dependencies and other outputs as well.

| Regeneration instructions | Names | Output manifests |
|---|---:|---|
| [Late product rate banks](../generators/late_product/WORDS.md) | 59 | [21 data modules](../tables/Uniform2754LateProductRateWords.sha256), [38 fixed-radix and check modules](../tables/Uniform2754LateProductRateFixed.sha256) |
| [D1 source modules](../docs/IncompleteAssignment.md#regenerating-d1-source-modules) | 32 | [57 modules](../docs/d1_generated.sha256) |
| [Load-seven terminal pages](#load-seven-terminal-pages) | 15 | [18 modules](Uniform2754TerminalSeven.sha256) |
| [Exact prefix dependencies](#exact-prefix-dependencies) | 15 | [124 modules](Uniform2754LateExactPrefix.sha256) |
| [Weighted projection receipts](#weighted-projection-receipts) | 1 | [25 modules](Uniform2754ChainLateProofDpSharedRows.sha256) |
| [Late direct scalar targets](#late-direct-scalar-targets) | 1 | [1 module](Uniform2754ChainLateProofDpDirectFees.sha256) |

These are source checks, not a build. The allowlist does not include
[excluded tables](../tables/README.md) or imports introduced by generated
files, such as the 50 weighted plans. Regenerate outside the working tree;
do not remove names from the clean-checkout allowlist for a local replay.

## Weighted projection receipts

From the repository root, set `T` to an absolute scratch directory outside
the source tree. Generate the inputs as described under [Reproducing the
weighted late inputs](#reproducing-the-weighted-late-inputs), then check the
24 tariff modules and their aggregate against the output manifest.

```sh
manifest="$PWD/data/Uniform2754ChainLateProofDpSharedRows.sha256"
timeout 60 python3 -B generators/Uniform2754LateWeightedShare.py "$T/LatePlans.txt" "$T/lean"
timeout 30 python3 -B generators/Uniform2754ChainLateProofDpSharedRows.py "$T/SharedPrices.txt" "$T/lean"
(cd "$T/lean" && shasum -a 256 -c "$manifest")
```

For a pilot, add `--pilot` to both commands to select date 32 and width 64.
The manifest covers only the 24 tariff modules and their aggregate in a
full run. The 50 `Uniform2754LateWeightedShareR*.lean` plan modules are
proof inputs, not receipts. The aggregate imports them, but its hash does
not cover their contents. To compare the plans across hosts, run this in
each fresh full build and compare the two lists:

```sh
(cd "$T/lean" && export LC_ALL=C && shasum -a 256 Uniform2754LateWeightedShareR*.lean) > "$T/plans.sha256"
```

The price file has 447 whitespace-separated records of eleven decimal
integers. Each gives the date, width index, load, plan load, three factor
numerators over 4096, the numerator and positive denominator of the
profile envelope scaled by `2048^load`, the initial ceiling in units of
`2^-256`, and the allocated ticks. Lean checks the tariff inequalities
in 24 modules and combines them with the 50 plan modules. The aggregate
module `Uniform2754ChainLateProofDpSharedRows` checks key coverage and the
sum of ticks. Its theorem `Rows.weightedProjection` bounds the projected
component used by `Rows.pooledFit`.

## Included (each under 2 MiB)

| File | Bytes |
|---|---:|
| `Uniform2753SidesCosts.csv` | 3,291 |
| `Uniform2754CarrierGuardStarts.csv` | 18,879 |
| `Uniform2754ChainRepairPhysicalBulk.csv` | 6,078 |
| `Uniform2754ChainRepairPhysicalCarrierStop.csv` | 6,012 |
| `Uniform2754ChainRepairPhysicalCarrierStopEnd.csv` | 383,123 |
| `Uniform2754ChainRepairPhysicalEndDebit.csv` | 23,202 |
| `Uniform2754ChainRepairPhysicalEndGuardBill.csv` | 60,766 |
| `Uniform2754ChainRepairPhysicalEndGuardDebit.csv` | 415 |
| `Uniform2754ChainRepairPhysicalPositive.csv` | 981 |
| `Uniform2754HighEndpointMarkerExact.json` | 5,276 |
| `Uniform2754HighSourceRollingBounds78_2_8.csv` | 589,395 |
| `Uniform2754WorkerMark0FirstFree.txt` | 24,563 |
| `UniformSum.json` | 3,663 |
| `alias29_guard.csv` | 900 |
| `alias29_high_totals.csv` | 46,923 |
| `build_timings.csv` | 102,882 |
| `deep_prefix.txt` | 84,164 |
| `high_extend_normmom.txt` | 1,101,886 |
| `pack_high_large.csv` | 1,007,723 |
| `pack_join_early.csv` | 117,716 |
| `pack_join_moments.csv` | 30,995 |
| `pack_rank_terminal.bin` | 49,928 |
| `rankterminal.bin` | 49,928 |
| `route_hits.txt` | 144,971 |
| `u34_gap_moments.csv` | 1,482,574 |
| `u34_gap_reprice.csv` | 39,054 |

## Reproducing the weighted late inputs

From the repository root run
`python3 -B generators/Uniform2754LateWeightedInputs.py OUTPUT`
with a directory outside the source tree. This uses the group endpoints in
`Uniform2754LateWeightedShare.py`, the rank prices in
`src/Uniform2754LateWeightedWalk.lean`, and the banks in
`src/Alias29Pooled.lean`. The script computes template counts from the
interval recurrence, compiles `Uniform2754LateWeightedSearch.cpp` in a
temporary directory, and prints both file hashes.

The reference run used arm64 macOS, Python 3.15.2, NumPy 2.5.4 and Homebrew
Clang 23.1.5 with `-std=c++17 -O3`. The generator now explicitly passes
`-ffp-contract=on` and, on x86-64 only, `-mfma`. Use an x86-64 CPU with
fused multiply-add support or an arm64 host. The search also requires
`timeout` on PATH. Disabling contraction can change the packed plan cells
and hence the exact prices. The hashes below identify the reference run.
If `LatePlans.txt` differs, check the [plan fields](#shared-late-weighted-plans)
and compare the [plan modules and receipts](#weighted-projection-receipts)
separately.
The exact repricing stage can be run separately with
`--prices-only` on a directory containing `LatePlans.txt`. It uses Python's
standard library and ignores the floating-point diagnostics. Lean checks
both the plan inequalities and the prices independently.

| External input | SHA-256 |
|---|---|
| `LatePlans.txt` | `15c84e50f1114ae831d3ae2e4998fcd9b0d3c1229fac7bcfa0200ead80370009` |
| `SharedPrices.txt` | `10d325835aa5e01a0589b6135e0c7f3e029f84a4d6a7072d98bf5097e3948b46` |

## Build timings (`build_timings.csv`)

Per-module compile measurements read by `../tools/schedule.py`. Columns: `module`, `wall_s`,
`cpu_s` (user + kernel), `peak_mib` (peak resident memory of the `lean` process, MiB), then
`source` and `match` (provenance; the report counts rows by source). To use timings from another
machine, pass a table with the first four columns as `--table`. Include the header even for
an empty sample. Use unique timing column names and one nonempty module name per row.
Each CSV row must have as many fields as the header, including any extra columns.
Leave empty fields in place and quote text containing commas so measurements do not shift.
`--schedule-out` must name a different file from the input table. Times and peaks must be
finite and nonnegative. Omit the row for an unmeasured module rather than entering
`NaN` or a negative sentinel. The same limits apply to scale factors, budgets and
adjusted peaks; `--mem-add-mib` may reduce peaks but not below zero.
The scheduler recomputes resident memory from the remaining jobs after each finish
time. It allocates at most one worker slot per module, but uses the requested worker
count for per-worker estimates. The reported critical path runs from a dependency
with no local imports to a final target, including zero-duration steps.

To find the modules that still need timings on the reported critical path, run
`python3 tools/schedule.py --list-missing-on-path`. This prints one module per line,
dependencies first, and nothing for a fully measured path. Use the same targets,
timing table and duration options as the report. The line count matches
`critical_path_without_row` in the corresponding `--json` report. If several paths
tie, the list follows the single path chosen by the scheduler.

Every row is a passing compile of one module with `lean -j 4 -R src -o .build/<M>.olean`
(the `tools/build.py` command), measured on one Windows 11 machine (18 threads, 32 GiB RAM)
that was running other Lean builds at the same time. Wall times are therefore inflated by
contention (24 rows have wall above 1.5 times CPU), and `cpu_s` is the better measure of work.
`peak_mib` is the peak working set (`PeakWorkingSetSize`). For the six modules of #30-#35 the
maintainer's maximum RSS (`/usr/bin/time -l`, `lean -j1`) was 2.2 to 2.6 GiB above our number
(ratio 1.48 to 1.64), consistent with import loading counted there and not here; pass
`--mem-add-mib 2600` (or `--mem-scale 1.65`) to `schedule.py` to approximate that measure.

`source` names the run and the commit it measured:

| source | processes x `lean -j` | sources measured |
|---|---|---|
| `run1219@main` | 3 x 4 | `main` from 56ed083 onward, 2026-12-19/20 (the checkout followed `main` during the run) |
| `before@7b80eef8`, `before@c7efee41` | 2 x 4 | that commit |
| `tables1@6bc1efa7` | 1 x 4 | that commit (modules unblocked by the published tables) |
| `expand@<commit>` | 1-2 x 4 | an import-narrowing branch; used only where `match` is `exact` |
| `cmem@pr` | 1 x 4 | the post-change sources of #30-#35 (PairBatch0-5, SeamClasses, PairCalc, Alias29PinSix, PairLaw, Alias29PinWeightData), measured before merge |

`match` says how the row relates to the sources at a9886aa:
`exact` (741 rows) means the module's `tools/build.py` stamp, a hash of its source and of the stamps of its
imports, equals the stamp at a9886aa, so the module and its whole closure were byte-identical. `post-change` (9 rows)
is a `cmem@pr` number for a module changed by #30-#35 that has no exact row. `stale` (1,062 rows)
means the module or something it imports changed since the measurement; the newest row is
used, from a `main`-based run when there is one. 2,273 of the 4,085 modules whose closure
reaches no excluded table have no row yet; `schedule.py` gives them a flagged default and lists them.

## Not included

These are too large for the repository (the rate bank `Uniform2753Rates28b0..5.xz` is left out as a
whole, although b0 to b2 are individually under 2 MiB). Regenerate them from the generators instead.
The uncompressed rate-bank outputs were reproduced byte for byte for b0, b2, b3 and b5 (see
`../generators/recovered/REPORT.md`); the `.xz` wrappers themselves may differ with the `xz` version.

| File | Bytes | Cited by | Regenerate with |
|---|---:|---|---|
| `Uniform2753Rates28b0.xz` | 131,184 | closure header | `generators/Uniform2754ChainPrefixProofAllDegrees.cpp`: `all 28 0 < ordinary.dat > rates28b0`, then `xz` (see `generators/recovered/REPORT.md` §1) |
| `Uniform2753Rates28b1.xz` | 1,641,172 | closure header | `generators/Uniform2754ChainPrefixProofAllDegrees.cpp`: `all 28 1 < ordinary.dat > rates28b1`, then `xz` (see `generators/recovered/REPORT.md` §1) |
| `Uniform2753Rates28b2.xz` | 1,885,248 | closure header | `generators/Uniform2754ChainPrefixProofAllDegrees.cpp`: `all 28 2 < ordinary.dat > rates28b2`, then `xz` (see `generators/recovered/REPORT.md` §1) |
| `Uniform2753Rates28b3.xz` | 22,422,400 | closure header | `generators/Uniform2754ChainPrefixProofAllDegrees.cpp`: `all 28 3 < ordinary.dat > rates28b3`, then `xz` (see `generators/recovered/REPORT.md` §1) |
| `Uniform2753Rates28b4.xz` | 37,242,416 | closure header | `generators/Uniform2754ChainPrefixProofAllDegrees.cpp`: `all 28 4 < ordinary.dat > rates28b4`, then `xz` (see `generators/recovered/REPORT.md` §1) |
| `Uniform2753Rates28b5.xz` | 38,229,352 | closure header | `generators/Uniform2754ChainPrefixProofAllDegrees.cpp`: `all 28 5 < ordinary.dat > rates28b5`, then `xz` (see `generators/recovered/REPORT.md` §1) |
| `Uniform2754CarrierStopCells.csv` | 8,651,489 | closure header | `generators/Uniform2754CarrierStopCells.py` (re-runs the stopped-carrier booking of `Uniform2754ChainRepairPhysicalBulk.py`) |
| `offblock_rank.dat` | 17,884,420 | generator offblock_advanced.cpp, generator pack_high_prep.py, generator pair_second_prefix.py | producer not identified; it is the rank input read by `offblock_advanced.cpp` (not reproducible from this repository alone) |
| `unified_small_prefix.txt` | 3,056,464 | generator unified_small.py | `generators/unified_small_prefix.py` writes `unified_small_prefix.cpp`, which is run as `x 3 1 0 < u32.in.tmp`; the rank input comes from `u32_build.py` (not included) |

The rate-bank input `ordinary.dat` (19,825,347 bytes, 6-block "end" version) is written by
`../generators/pack_high_prep.py`, which also needs `offblock_rank.dat` (not included, see above).

## Exact prefix dependencies

From a clean checkout, set `T` to an absolute scratch directory outside
the source tree. The [generator](../generators/Uniform2754LateExactPrefix.py)
reads the prefix and weighted sources in `src/` and the packed alphabet
in `Alias29Alphabet.lean`. Run from the repository root:

```sh
manifest="$PWD/data/Uniform2754LateExactPrefix.sha256"
python3 -B generators/Uniform2754LateExactPrefix.py "$T/exact"
(cd "$T/exact" && shasum -a 256 -c "$manifest")
cmp "$T/exact/Uniform2754LateExactPrefixFold.lean" src/Uniform2754LateExactPrefixFold.lean
```

The [manifest](Uniform2754LateExactPrefix.sha256) covers all 120 exact
modules and the four weighted rank tables, including the copy of
`Uniform2754LateExactPrefixFold` already in `src/`. Keep the tracked copy.
The hashes compare source bytes; they do not check the Lean proofs.

## Shared late weighted plans

After generating the [exact prefix dependencies](#exact-prefix-dependencies), run
`python3 -B generators/Uniform2754LateWeightedShare.py LatePlans.txt OUTPUT`
with an output directory outside the source tree. The optional `--pilot`
selects date 32 and width 64, covering loads 10 through 28.

`LatePlans.txt` has 447 whitespace-separated records. Numbering fields from 1:

- **1–6:** last date, width index, load and three factor numerators over
  4096, all decimal integers.
- **7–8:** the normalized proposal cost from Python and the price estimate
  from the C++ search. These floating-point diagnostics may vary across
  hosts. Both fields must be present, but `read_plans` ignores their values
  for plan generation and exact repricing.
- **9 onward:** one `excess,ratio,packed` triple per date, from zero through
  the last date. The first two numbers are decimal integers over 65536.
  The third is hexadecimal in the format of `Uniform2754LateWeightedRecipe`.

Plan generation and exact repricing select the largest load in each of
50 groups. The plan module uses every date of that record. Repricing uses its factors
and the initial ceiling computed from the date-zero ratio and packed cells.
A later step can therefore change a plan module without changing
`SharedPrices.txt` or any of the 25 receipt hashes.

Each of 50 modules checks a plan at its largest load and computes a
separate initial ceiling for each covered load. The 447 resulting
`Fast.Shared` bounds still need the profile tariff inequalities in
`Fast.Shared.census_sum` to certify the projected charges.

## Late projection receipts

Run `python3 -B generators/Uniform2754ChainLateProofDpRows.py INPUT OUTPUT`
with the integer prefix weights `W5Upper.csv` and projection allocations
`W5Bills.csv` in INPUT. These are external products of W5Upper.py and
W5UpperCheck.py. The generator reads 72,144 weights and 447 budgets.
Use `--pilot` to emit only the grouped row at date 32, width 64 and load 28.
Keep OUTPUT outside the source tree. Each generated module checks its
projection budget by kernel reduction. The aggregate module checks that
the keys cover the required rows. The forward bound on the supplied
weights is the separate `Rows.ReceiptMasses` hypothesis.

## Late direct scalar targets

From the repository root, use a scratch directory `T` outside the source
tree and check the generated module against its [manifest](Uniform2754ChainLateProofDpDirectFees.sha256):

```sh
manifest="$PWD/data/Uniform2754ChainLateProofDpDirectFees.sha256"
python3 -B generators/Uniform2754ChainLateProofDpDirectFees.py "$T/direct"
(cd "$T/direct" && shasum -a 256 -c "$manifest")
```

The 66 inputs in `Uniform2754LateDirect.csv` give twelve-date opening numerators and tick
ceilings for widths 16, 32 and 64 (indices 0, 1 and 2) and loads 7 through
28. The replay uses the corrected fourth-date prices from load 9 onward.
It pools continuations above ten active labels and rounds stored values
upward before reuse. The generator includes the twelve whole-cell
allowances for loads 3 through 6.

The generated Lean module checks the conversion of each numerator to ticks
and the sum of all allowances. The two hypotheses of `Rows.weightedDirect`
still require bounds on the small-load charges and on the direct recurrence.

## Load-seven terminal pages

Run `python3 -B generators/Uniform2754TerminalSeven.py OUTPUT` with an
external output directory on the Lean search path. The generator checks
the 18 output modules against `data/Uniform2754TerminalSeven.sha256`
before writing them. Build `Uniform2754ChainOrderedProofNativePortableJoin7`
to obtain `Sparse.Index.Final7.terminalPrices` and `roundedPrices` for
the twelve dates. The load-seven slice of the nine earlier columns is
in `Uniform2754ChainOrderedProofNativeNine7`.

The JSON contains the two partial rate banks from the load-six calculation,
the sparse degree-three deck and the load-seven terminal keys. Each key
is the integer encoding used by `Sparse.Index.rank` or `pairRank`, grouped
by block and then by kept and pooled rows. The fourth column visits the
same kept keys in groups ordered by x and y+z. The generated modules check
the rate proposals in Lean. The manifest is a reproducibility check.

## Incomplete area blocks

[AreaBlocksCost.py](../docs/reduction/scripts/AreaBlocksCost.py), which prices the area bounds of
[AreaBlocks2752](../docs/reduction/AreaBlocks2752.md), reads two generated files that are not in
git. Pass their paths to the script; it checks both hashes before use.

| File | sha256 | Produced by (private tree) |
|---|---|---|
| `stage_moments.csv`: stage moments A0…A28 per width, load q and date t | `0bdf543c440c440e1485f6d6cf88501e32a887d3af949f71717aa4e54373e75c` | `stage_replay.sh` (`stage_prefix.py` on the saved gap26, backward, shortlag and forced_age inputs of `STAGES.md`) |
| `pack_join_incomp.csv`: D1 forecast rows, whose `tail` column is the L > 8 area share | `8ef3d7004da67dfaae9c9df69aeb7970fcb0a4177e47b794f6e2c50ecc15b7ac` | `pack_join_incomp.sh` (`pack_join_incomp.py` after the marks, end, short, edge and tilt passes, on the b = 28, 32 suffix tables) |

Neither pipeline is a cheap port: each needs saved intermediate tables of its own.
