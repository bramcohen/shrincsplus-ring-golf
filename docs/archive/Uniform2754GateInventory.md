# Uniform2754 gate inventory

This is a read-only analysis. Nothing was built, and no Lean or WSL was run. Every figure comes from git refs.

- Refs: the shared branch at 3e53e9e18 (it moved from 2d6b575f0 to ca5af5a2a to 3e53e9e18 during the runs; the closure and totals did not change), the two D1 working branches at eaca76a7c and c80cfa652, and the B1 Linux calibration at 5bfffff7a.
- Reproduce with `python -I -B gate_inventory.py --audit-dir <source directory>`.
- The run takes about 40 s and writes `gate_inventory.csv` (per component), `gate_inventory_modules.csv` (per module) and `gate_inventory.txt`.

## Closure (step 1)

The script reuses `Uniform2754SourceSize.py` and `Uniform2754RuntimeEstimate.py` (commit 2ed3e15fa) unchanged.

- **Tree.** The composite tree is the shared branch, with every file changed on the D1 working branches overriding its copy. Imports are parsed from each Lean header; Mathlib and the other public libraries are excluded.
- **Roots.** The closure follows the audit's 12 target groups, 65 roots in all:
  - I2 final: FinalBands21, Messages21, PacketEvidence21, Rows21
  - the CH20 roots
  - every top-level module changed on the D1 working branches
  - the Worker CH21-34 modules
  - the 2753 draft complete
- **Result.** No roots are missing and no imports are unresolved. The union is **12,505 modules**.
  - The audit's 11,844 rose mainly because the D1 rule takes every module changed on the branch as a root, including pilots.
- **Narrower scopes.** "I2 final" alone, which `Uniform2754Final.md` (not in this repository) calls the current conditional theorem, is 5,435 files, 131.95 MiB and 24.0 CPU worker-h. I2 + D1 + Worker is 7,664 files and 162.26 MiB, and takes 25.2 h on 2 workers on the CPU basis.

## Gates (union of all targets)

| Gate | Limit | Current | Ratio | Basis |
|---|---:|---:|---:|---|
| Total size | 32 MiB | **541.57 MiB** | 16.9x | measured bytes |
| Total size with every literal of 32+ digits stripped | 32 MiB | 51.80 MiB | 1.6x | measured |
| Per-file size | 8 MiB | 2 files over: PairedLowProfile28B7 at 18.28 MiB and 28B9 at 18.31 MiB | | measured |
| Entries (files plus directories) | 1,000 | **12,505 .lean + 98 dirs = 12,603** | 12.6x | measured |
| Time on 2 workers, CPU basis, audit model | 10 h | **45.63 h** (critical path 15.66 h) | 4.6x | 70.61 worker-h measured, 20.66 worker-h estimated from size |
| Time on 2 workers, Linux-scaled (x0.947) | 10 h | 43.23 h | 4.3x | same |
| Time on 2 workers, CPU basis, estimated tables re-priced | 10 h | **36.26 h** (critical path 4.29 h) | 3.6x | 70.61 worker-h measured, 1.91 worker-h estimated |
| Peak memory, largest single job | 24 GiB | **17.05 GiB** (Load21Stage1) | 0.71x | measured (Darwin peak x1.157) |
| Peak memory, 2 concurrent jobs | 24 GiB | 24.00 GiB (the scheduler holds to the cap) | fits | measured peaks |

Sources for the limits:
- The 32 MiB total, 8 MiB per file and 1,000 entries including directories come from `DEPENDENCIES.md:113`, which cites the contest's `verifier/check_submission.py`.
- The 10 h, 2 CPUs and 24 GiB are as given in the brief.

Notes on the time figures:
- **Why the audit model and the re-priced figure differ (45.6 h against 36.3 h).**
  - The audit's estimator prices modules with no timing record by family seconds per byte.
  - So `Uniform2754CarrierSlackTable` (3.6 MiB, 63% literal, on a D1 working branch, no record) gets 15.27 CPU h. That job alone is the 15.66 h critical path.
  - The re-priced run instead uses the p90 rate of the 873 measured generated tables that use `decide`: 76.3 CPU s/MiB (median 39.5).
  - CarrierSlackTable then comes to 0.15 h, and TerminalMainTail drops from 2.93 h to 0.01 h.
- **The true value is somewhere between the two.** CarrierSlackTable runs `decide +kernel` over 30,186 cells with big-integer products, so a single measured run would settle it.
- **Both are far above 10 h.** Even at 36.3 h, the measured work alone (70.6 worker-h) needs a 72% cut to fit 20 worker-h.
- **Coverage.**
  - 11,730 modules have a record of the same source (sha), 14 by name on older source, and 761 are estimated from size.
  - The 962 `.lean.log` files with cumulative-profiling totals, which cover RimArithmetic and SmallPanel, are reported as a cross-check only, because logs carry no sha.

## Components (step 2)

**Grouping rule.**
- The first matching name prefix in `COMPONENTS` in the script wins. The list is ordered so that longer families come first, for example ChainOrderedProofNative before ChainOrdered before Chain.
- Alias29 modules split by the first CamelCase word after `Alias29`. Any other unmatched `Uniform2754*` module takes its first CamelCase word, marked "(fallback)".
- Fallback groups under 0.25 MiB and 0.25 CPU h are pooled into "small misc".
- The result is 63 components.
- The named families OldShare/OldGap, GapPlan and Joined have **no modules in the closure** at these refs. HighLoadEarly has 3 and HighEndpoint 33.

**Column definitions.**
- **CPU h** is the per-component sum of single-job CPU seconds, from the audit join.
  - Measured means a record from `Uniform2754ChainProofMetrics.csv` or another metric file on main, on the same sha or the same name.
  - Est means a size-model estimate.
  - Alt h is the re-priced estimate.
- **Peak** is the largest *measured* peak in the component, Darwin RSS x1.157 (the B1 Linux ratio).
- **Gen** is the generated-table flag:
  - "yes" means at least 50% of the component's bytes are in modules whose 32+ digit literals make up more than 30% of the bytes, or whose bytes are more than 60% hex digits.
  - "part" means 10–50%.
- **Decide** is the count of `decide` and `native_decide` tokens.
- **Yes and decide together** mark data checked by `decide`: candidates for kernel-evaluated closed forms.

### Top 15 by source MiB

| # | Component | Files | MiB | Literal-free MiB | CPU h (source) | Peak GiB | Gen | Decide |
|---:|---|---:|---:|---:|---|---:|:-:|---:|
| 1 | RimArithmetic | 771 | **343.90** | 10.68 | 4.56 (measured) | 10.61 | **yes** | 22,633 |
| 2 | PairedLowProfile | 18 | 50.45 | 0.20 | 0.08 (measured) | 3.37 | **yes** | 24 |
| 3 | PairedLowRun | 920 | 40.09 | 1.61 | 2.11 (measured) | 14.89 | **yes** | 1,710 |
| 4 | PairedHigh | 368 | 19.02 | 0.60 | 1.29 (measured) | 9.94 | **yes** | 1,402 |
| 5 | ChainCompactStore | 12 | 11.06 | 0.04 | 0.04 (measured) | 7.40 | **yes** (data only, checked downstream) | 0 |
| 6 | ChainLateProof | 135 | 10.34 | 0.66 | 1.03 (measured) | 12.23 | **yes** | 89 |
| 7 | WorkerOrdered | 75 | 4.70 | 0.17 | 0.11 (91% measured) | 6.46 | **yes** | 79 |
| 8 | PairedLow (other) | 52 | 4.27 | 0.14 | 0.16 (measured) | 10.73 | **yes** | 64 |
| 9 | Alias29End | 181 | 3.73 | 0.49 | 1.14 (measured) | 6.73 | **yes** | 399 |
| 10 | CarrierSlack | 2 | 3.63 | 1.36 | 15.34 audit est / 0.15 alt (**estimated**) | none measured | **yes** | 21 |
| 11 | WorkerPrice | 31 | 2.81 | 0.12 | 0.06 (95% measured) | 5.12 | **yes** | 32 |
| 12 | ChainWarmProof | 599 | 2.69 | 1.97 | 2.84 (measured) | 12.62 | part | 10,130 |
| 13 | ChainCompact (other) | 69 | 2.58 | 0.28 | 0.22 (measured) | 9.52 | **yes** | 467 |
| 14 | small misc (Alias29) | 551 | 2.52 | 2.20 | 1.10 (measured) | 9.44 | part | 3,549 |
| 15 | SmallPanel | 482 | 2.26 | 2.26 | 5.69 (measured) | 12.19 | | 18,326 |

The top 15 add up to 503 MiB. The 20 "yes" components hold 512 MiB, and generated-table modules alone hold 503.0 MiB in 1,527 files. The rest of the closure, the literal-free proof text, is 51.8 MiB. That is still 1.6x the cap even with every table moved to closed forms.

### Top 15 by CPU h

| # | Component | Files | MiB | CPU h | Measured h | Estimated h | Alt h | Peak GiB | Gen |
|---:|---|---:|---:|---:|---:|---:|---:|---:|:-:|
| 1 | CarrierSlack | 2 | 3.63 | 15.34 | 0 | 15.34 | 0.15 | none measured | yes |
| 2 | ChainPrefixProof | 483 | 2.07 | 6.03 | 6.03 | 0 | 6.03 | 14.53 | part |
| 3 | SmallPanel | 482 | 2.26 | 5.69 | 5.69 | 0 | 5.69 | 12.19 | |
| 4 | LoadNN stages (Load15–21) | 98 | 0.84 | 5.42 | 5.42 | 0 | 5.42 | **17.05** | |
| 5 | Alias29Check | 220 | 0.84 | 4.87 | 4.87 | 0 | 4.87 | 8.74 | |
| 6 | RimArithmetic | 771 | 343.90 | 4.56 | 4.56 | 0 | 4.56 | 10.61 | yes |
| 7 | Uniform2753 draft/sides | 248 | 0.84 | 4.12 | 4.11 | 0.01 | 4.12 | 15.85 | part |
| 8 | ChainRadiusProof | 447 | 1.78 | 4.08 | 4.08 | 0 | 4.08 | 12.13 | part |
| 9 | Terminal (TerminalMainTail) | 1 | 0.69 | 2.93 | 0 | 2.93 | 0.01 | none measured | yes |
| 10 | ChainWarmProof | 599 | 2.69 | 2.84 | 2.84 | 0 | 2.84 | 12.62 | part |
| 11 | ChainOrderedProofNative | 209 | 1.01 | 2.80 | 2.80 | 0 | 2.80 | 12.79 | part |
| 12 | ChainBins | 245 | 0.99 | 2.55 | 2.55 | 0 | 2.55 | 13.97 | |
| 13 | ChainRepair | 567 | 1.70 | 2.46 | 2.46 | 0 | 2.46 | 11.89 | |
| 14 | PairedLowRun | 920 | 40.09 | 2.11 | 2.11 | 0 | 2.11 | 14.89 | yes |
| 15 | ChainFootprint | 85 | 0.43 | 1.90 | 1.90 | 0 | 1.90 | 15.18 | yes |

CPU h is single-job CPU worker-hours. On 2 workers the makespan is about the sum divided by 2, since the schedule is bound by total work.

## Reading

1. **Size is dominated by generated tables.**
   - RimArithmetic, PairedLow* and PairedHigh together are about 457 MiB of the 542 MiB, and all are literal data checked by `decide`. They are the prime targets for kernel-evaluated closed forms.
   - ChainCompactStore (11 MiB) has no `decide` of its own; its consumers check it.
   - Replacing the tables cannot reach 32 MiB by itself, because the literal-free text is 51.8 MiB.
2. **The file count is the hardest gate.**
   - 12,603 entries against 1,000 is a 12.6x reduction even after sizes are fixed.
   - The largest file counts are Alias29 (2,062 files, 14.3 MiB and 10.6 CPU h across its subgroups), PairedLowRun (920), RimArithmetic (771), ChainWarmProof (599), ChainRepair (567), WorkerProfile (524), ChainPrefixProof (483) and SmallPanel (482).
3. **Time is about 36 h against 10 h on measured work.**
   - The CPU-heavy components are proof scripts, not tables. RimArithmetic is the one exception, at 4.6 h.
   - The 15.3 h CarrierSlackTable figure is an artifact of the size model until it is measured.
4. **Memory fits.** No single job exceeds 17.05 GiB (Linux-scaled), so 2 concurrent jobs stay under 24 GiB only by pairing light jobs with the heavy Load and draft jobs.
