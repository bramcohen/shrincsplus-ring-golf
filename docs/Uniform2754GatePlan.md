# Generating the tables in Lean: plan for the source-size gate

**Target.** This note concerns the source-size gate, checklist item 4.1, which lists this plan under it ([CHECKLIST.md](CHECKLIST.md), section 4, "Submission gates (absolute; held behind the proof)"). Terms: [docs/GLOSSARY.md](GLOSSARY.md).

This is the work plan for replacing generated table literals with Lean definitions, one task per family.

**How it was made.** This is a measurement-only analysis: nothing was built, and no Lean was run.
- **Measured** figures come from recorded build logs and metrics: the B1 pilots, the PairedHigh port and the inventory's metric join.
- **Estimated** figures are my arithmetic on those records.
- Every figure is marked one way or the other.

**Companion files.** `gate_generators.csv` (not in the public tree) has one row per family. The helper scripts are `gg_pat.py`, `gg_rimlog.py`, `gg_merge.py` and `gg_csv.py` (none of the four is in the public tree).

**Refs:**
- the shared branch at 1287a0fc9 (not in the public tree);
- the existing survey on the CH24 working branch (`Uniform2754GeneratorPortSurvey.md`, not in the public tree);
- B1 pilots on the B1 working branch (34636193e, bf1118402, a498760c5; not in the public tree).

All paths below are in the source directory `src/` unless noted.

## Terms used

| Term | Meaning |
|---|---|
| Gate | A contest submission limit (`RULES.md:240`; the contest's rules file, not in the public tree): at most 1,000 entries including directories, 8 MiB per file, 32 MiB in total. A clean build plus kernel replay must fit 10 h on 2 CPUs and 24 GiB. |
| Family | A group of generated modules made by one generator; names follow the gate inventory (`archive/Uniform2754GateInventory.md`). |
| Literal | A large hex or decimal number pasted into a `.lean` file by a Python or C++ generator. |
| Route K (kernel recompute) | Delete the literal and use the Lean function that computes it. The kernel evaluates the function wherever a proof needs the value. The kernel keeps no cache across declarations, so K is cheap only where the value is read once. |
| Route E (`eval%`) | Write `def t := eval% f args` (Mathlib `Mathlib.Tactic.Eval`). The Lean interpreter runs `f` at build time and puts the resulting literal into the compiled `.olean` file, not into the source. The kernel then checks exactly what it checks today. |
| Route W (kernel whnf at elaboration) | The same as E, but the kernel's own evaluator produces the literal. B1's `late28_ints%` elaborator (`Uniform2754BuildLate28PackedWhnf.lean`, not in the public tree) does this. It is slower than E but needs no computable mirror of the function. |
| I2 final | The import closure of the current conditional final theorem (FinalBands21 and FinalPacketEvidence21, neither in this repository; the top theorem on `main` is `fundedMessages21`, [TOP_OF_CHAIN.md](TOP_OF_CHAIN.md)): 5,435 files, 131.95 MiB, 24.0 CPU h. |
| Union | All 12 audit target groups together: 12,511 files, 543 MiB in this plan. The [archived inventory](archive/Uniform2754GateInventory.md) used a different composite tree (65 roots including D1 pilots): 12,505 files, 541.57 MiB. Neither count describes the [initial public import](../tables/README.md) of 55 roots. |

## Summary

**Size.**
- In the I2 final closure, the in-progress tasks plus tasks 2 to 5 take the source from 131.95 MiB to **about 19 MiB**, for about +0.15 to +0.7 CPU h (estimated).
- For the union of all targets the result is **about 87 MiB**:
  - about 28 MiB of tables come from float-based or external data and cannot be ported;
  - about 52 MiB is ordinary proof text.

**Files.** Porting barely changes the 12,609 entries (12,511 files plus 98 directories, T9). The archived inventory counted 12,603 (12,505 plus 98). File count is the binding gate after the size fix, and merging modules is the lever (task 9).

**Time.** I2 final is already 24.0 CPU h measured, against the 20 CPU h that 10 h on 2 CPUs allows. The heavy items are proof families, not tables.

## Tasks already started

### S1. massDP in place of the mass CSV tables (owner: Dan) — WITHDRAWN as a port task

> **Withdrawn, 18 Dec.** Dan's j = 0 pilot (7c609050, not in the public tree) found that at j = 0 the census collapses to the
> block-fold entry state: 30 of 240 profiles are zero, so CensusMass at j = 0 is EntryBound alone.
> The ruling is that CensusMass splits per date into entry-distribution statements, with no DP port.
> The `pack_high_more` CSV tables therefore stay as data for now, and are counted under T8 (not
> portable for now). The text below is kept for the record.

**Goal.** Replace the census-mass tables with a Lean recurrence, `massDP`, mirroring `pack_high_more0.cpp:195-211`. The plan has two steps:
1. Prove census ≤ massDP by block induction.
2. Prove massDP ≤ (current table) by the kernel. Then drop the tables where consumers can use `massDP` directly.

**What the tables are** (generator chain):
1. `compute.cpp` turns `tail.in` (19.5 MB, built by `high_cap_inputs.py`) into `high.cache` (115.7 MB of `long double`).
2. `high_extend_mom.cpp` and `pack_high_more{0..3}.cpp` turn `mom.in` (9.4 MB, built by `high_moment_gen.py`) into `high_extend_normmom.txt` and `pack_high_more*.txt`.
3. The Python CSV-to-Lean writers turn those into Lean modules.

**The modules in the closure, all outside I2 final:**

| Module family | Files | MiB | Content | Generator |
|---|---:|---:|---|---|
| `Uniform2754WorkerPriceTable*` | 28 | 2.81 | archived moments | `Uniform2754WorkerPriceTableGen.py` |
| `Uniform2754WorkerProfileFit*` | 523 | 0.88 | 60,288 mass entries | `Uniform2754WorkerProfileFitGen.py` |
| `Uniform2754HighEndpoint*` | 33 | 0.24 | ticks and prices | |
| **Direct total** | **584** | **3.9** | | |
| `CarrierSlackTable` | 2 | 4.93 | packer output | |
| `WorkerOrderedPriceEnd*` | 53 | 4.65 | packer output | |

- In the WorkerProfileFit modules, 0.83 MiB of the 0.88 MiB is data. Its numbers have fewer than 32 digits, so the inventory's literal count misses them.
- CarrierSlackTable and WorkerOrderedPriceEnd are downstream of the float packer (`Bulk.py`), not of the masses alone. massDP does not remove them unless the packer's choices are also re-derived.

**Cost.**
- Measured, C++ `long double`, macOS: each `pack_high_more` file runs 25–26 (width, load) instances in about 98 CPU s at 160 MiB peak. That is about 4 s per instance. The four files cover about 101 instances in about 390 CPU s.
- Estimated, kernel: about 1e4–1e5x slower per arithmetic operation than native `long double`. A literal port of the recurrence would take about 1,000–10,000 CPU h, so it is not feasible.
- Estimated, route E (interpreter on round-up fixed-point `Nat`, at 50–500x native): about 6–55 h. Also too heavy.
- Inputs: if `massDP` needs `mom.in` and `tail.in`/`high.cache` as data, that is about 29 MB of inputs, more than the tables it replaces.

**Gain.**
- The main gain is **files**: about 550, mostly the 523 single-row WorkerProfileFit modules, which take 6–16 GiB each.
- Size gain is about 3.9 MiB direct, plus about 9.6 MiB more only if the packer outputs are also re-derived.

**Acceptance.**
1. A one-instance pilot (a single width and load, for example u = 64, q = 35) evaluates `massDP` by `decide +kernel` in at most a few minutes.
2. `massDP` takes at most a few KB of input data.
3. Then the full family comes in at ≤ 50 files, ≤ 0.5 MiB and ≤ +1 CPU h.

If the pilot exceeds that, keep the tables as kernel-checked bounds and take only the file-count gain by merging the 523 rows (task 9).

### S2. Stage the PairedHigh `eval%` modules (measured, small)

**Goal.** Swap the 35 PairedHigh table modules for ones whose literals are rebuilt by `eval%` from the existing Lean generator.

**The modules** (only `Uniform2754ChainCompactHigh` and `Uniform2754ChainCompactHighFast` are in `src/`; the others are excluded generated modules listed in `tables/EXCLUDED.csv`, not in `src/`, checklist 4.1):
- Generators, kept as they are:
  - `Uniform2754ChainCompactHigh.lean` (imports `Uniform2754PairedHighMass`, `Mathlib.Tactic.Eval`);
  - `Uniform2754ChainCompactHighFast.lean` (the `buildFast` evaluator at line 42);
  - `Uniform2754ChainCompactHighQ30.lean`, `Q34.lean`, `Q44.lean` (one `def sQ{q}B{b} := eval% buildFast …` per table).
- Replaced: the 35 `Uniform2754PairedHigh{tag}Data.lean` modules, where `tag` is:
  - Q30B10..Q30B2, Q30B1U16, Q30B1U32;
  - Q34B10..Q34B2, Q34B1U16, Q34B1U32, Q34B1U64;
  - Q44B10..Q44B2, Q44B1U16, Q44B1U32, Q44B1U64.
- Not built in the submission: `Uniform2754ChainCompactHighAudit{30,34,44}` (equality audits against the old literals) and `Uniform2754ChainCompactHighWrapper` (pilot).

**Import change, made by `python3 -B Uniform2754ChainCompactHigh.py --staging DIR`:**
- In each Data module, `import Uniform2754PairedHighTailCap` becomes `import Uniform2754ChainCompactHighQ{q}`. TailCap stays available transitively through Q → Fast → ChainCompactHigh → PairedHighMass → TailCap, and none of these import a Data module, so there is no cycle.
- `localWords`, `tailWords` and `wideWord` become lookups into `Compact.Generated.s{tag}`. `output` and `tails` are unchanged, so the downstream K and Bundle modules compile against the same names.

**Cost (measured, `Uniform2754ChainCompactHigh.md` and `…Metrics.json`, neither in this repository, Darwin):**
- Generation: Q30 35 s, Q34 42 s, Q44 65 s; about 150 CPU s in total, ≤ 0.95 GiB.
- Audits: 5.4 s.
- Wrapper replay: 21.7 s against the historical 18.1 s for the same unit.

**Gain (measured):** 19.33 MB → 0.21 MB, so −18.6 MiB, +5 files.

**Acceptance.**
1. The family is ≤ 0.6 MiB and ≤ 373 files.
2. All PairedHigh K and Bundle modules replay against the staged tree, with the added CPU ≤ +0.2 h in total.
3. `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`.

The full replay of the stage modules is the one outstanding step.

## Tasks, in order

The open questions come first because they decide the route for the largest families.

### T0a. Confirm that `eval%` is allowed (CH43; desk check done here, owner to confirm)

The rules come from the contest's `RULES.md` (the copy last changed 2026-11-19).
- I did not verify that this copy matches the pinned be1a028e that `DEPENDENCIES.md:113` cites.

What the rules say:
- `RULES.md:208`: "the certificate must pass Lean's kernel against the organizer's definitions. Its transitive axiom dependencies may contain only `propext`, `Classical.choice`, and `Quot.sound`."
- `RULES.md:240-246`: entries, sizes, headers and allowed imports. `Mathlib` and `Lean` are allowed.
- `RULES.md:297-300`: images "may be literals or generated in Lean; the proofs must cover the exact resulting terms."
- `RULES.md:302-305`: "the submitted exports may not depend on `sorry` or `native_decide`."
- `RULES.md:307-309`: the verifier builds, exports and "replays the proofs through Lean's kernel."
- `verifier/comparator.json`: `permitted_axioms` is exactly those three.
- `verifier/check_submission.py`: no token scan (only the header check at line 59, symlinks at line 120, imports and sizes).
- `verifier/verify.py:32-33`: 600 min wall, 24 GiB.

**Reading.** Nothing forbids `eval%` or the route W elaborator. Neither adds an axiom. Their build time counts against the 10 h.

**Acceptance.**
- The owner confirms that `RULES.md` matches be1a028e.
- `#print axioms` on one E-built module shows only the three axioms.

### T0b. Time one RimArithmetic block under E (blocks T6)

**Setup.** Take `Uniform2754RimArithmeticFusionLate34TrimBlock500At90N6`, with `both`, `finalTable` and the banks `aK` as `eval%` terms. B1's `Uniform2754BuildRimCompact.py` can be extended with an E mode. Build at -j1.

**Measured references:**
- Literal block: 59.8 s, 9.48 GiB (Linux).
- Kernel-recompute "lite" variant: 158.1 s over 8 modules, 6.18 GiB. As one module it died at 12 GiB.
- Route W on the Late28 cut (0,0): 4,903 s against 3,397 s, or +44%.

**Estimate:** +2 to +26 s per block. The low end applies PairedHigh's ratio (generation was 6% of check time); the high end is route W's +44%. Peak memory is unchanged.

**Acceptance.** The block's wall time is ≤ 1.2 × 59.8 s and its peak ≤ 9.5 GiB. Otherwise use route W at about +44%.

### T0c. Time one PairedLowRun module against the literal-free profile (blocks the T3 route choice)

**Setup.** Build `Uniform2754BuildProfileRun18B7` and one of its X checks. The literal-free profile is B1's `Uniform2754BuildProfileCompact`.

**Measured references:**
- The literal-free profile checks in 0.5 + 70.4 s, against 71.0 + 39.8 s with literals.
- Today, Run18B7 modules take 2.7–8.7 s each.

**Estimate under K:**
- q = 18 modules: +1–2 s each.
- q = 28 modules: up to +23 s each.
- All about 550 q ≥ 18 modules: about +1.5 h, up to +3.5 h.

**Estimate under E:** about 0.

**Acceptance.** Run18B7 X modules are ≤ 1.3x today. If they are not, use E for the profile.

### T1. PairedLowProfile (18 files, 50.45 MiB, in I2 final)

**(a) Replacement** (`Verified`, `Uniform2754PairedLowCompact.lean:11`):
- `low` and `wide` are exactly `(capital registered 16 b k d wide i, slab registered 16 b k d wide i)`, using `capital` and `slab` from `Alias29ContactsPairStride.lean:17` and `:14`.
- `high` is the upper envelope `raised` (`Uniform2754SmallRegenerate.lean:10`), checked by `coversMatrix` (`Uniform2754PairedLowCompare.lean:5`).
- B1's `Uniform2754BuildProfileCompact.lean` already writes these out for 28B7.

**(b) Route E,** because the tables are read as data by about 550 PairedLowRun modules, and K would recompute the cells in each one (T0c). K is acceptable if T0c comes back small.

**(c) Cost (measured on 28B7):** 70.9 s literal-free against 110.8 s with literals. Under E the estimate is −0.05 to +0.03 h for the four profiles.

**(d) Not portable:** nothing.

**Acceptance.**
- The family is ≤ 0.1 MiB and ≤ 18 files, with no file over 8 MiB. This removes both current violations, Profile28B7 and 28B9 at 18.3 MiB.
- The added CPU is ≤ +0.1 h.

### T2. PairedLowRun (920 files, 40.09 MiB, in I2 final)

**(a) Replacement.**
- `offers` packs the 208-bit digits of `raw` at the cells chosen by a mask.
  - For q ≠ 17, `raw = trimStage Profile.data q D b source` (`Uniform2754PairedLowTrim.lean:36`).
  - For q = 17, `raw = stage …` (`Uniform2754PairedLowCompact.lean:54`).
- The X modules check this with `test raw offers` (`Uniform2754PairedLowCache.lean:11`).
- `enormous` is checked by `wideTest` (`Uniform2754PairedLowCarry.lean:3`).
- The mask is a choice from `uniform2754_paired_low_mask{q}_6_4.json` and stays as a small literal.
- Needed: an array-based evaluator for the stage DP, about 150 lines, modelled on `Uniform2754ChainCompactHighFast.lean`.
  - The reason: `memo` (`Alias29ContactsPairTapeCanon.lean:4`) shares values only inside the kernel, so compiled code would recompute exponentially.

**(b) Route E only.** `result` is a cache that the next of the 9 levels reads. Under K every level would recompute all the lower ones, an estimated 10x of today's 2.11 h.

**(c) Cost.** X checks: 1.58 h measured, unchanged. Generation: +0.1 to +0.6 h (estimated from PairedHigh's 6%), less the 0.18 h measured for parsing the current data modules.

**(d) Not portable:** the masks. They are kept as literals of under about 1 MiB in total.

**Acceptance.** The family is ≤ 2 MiB, files are unchanged here (merging is task 9), and the added CPU is ≤ +0.6 h.

### T3. PairedLow (other): Matrix, Upper, Q·M (52 files, 4.27 MiB, in I2 final)

**(a) Replacement.**
- `PairedLowMatrix.slab9` is a cache of `capital`/`slab`: its own fallback case already reads `capital registered 16 9 …`.
- `PairedLowUpper.peak9` is a `raised`-style envelope at b = 9.

**(b) Route E,** because the profile machinery reads these as data.

**(c) Cost:** about 0 h (estimated); today the whole family takes 0.16 h (measured).

**(d) Not portable:** nothing.

**Acceptance.** The family is ≤ 0.2 MiB and the added CPU ≤ +0.05 h.

### T4. Alias29Eval and Alias29CachedRows (143 files, 1.92 MiB, in I2 final)

**(a) Replacement.** Every literal is the right-hand side of `code b s m k a c = …` (`Alias29FastRows.lean:253`).

**(b) Route E.** `CachedRows` exists to avoid recomputing these values downstream.

**(c) Cost:** about 0 (estimated); 0.61 h measured today, unchanged.

**(d) Not portable:** nothing.

**Acceptance.** The family is ≤ 0.2 MiB.

### T5. ChainLateProof (135 files, 10.34 MiB; union only)

**(a) Replacement.** No Lean generator exists yet.
- Port `Uniform2754ChainLateProofShapes.py`: a memoized DFS over dyadic intervals, with `Nat` prices in radix 2^112. That is about 40 lines with a `HashMap`.
- The node checks stay: `check` (`Uniform2754ChainLateProofGraph.lean:17`).

**(b) Route E.** A K version would need a bottom-up fold to avoid exponential recursion.

**(c) Cost.** About +0.01 h (estimated: 6,121 nodes at h = 11). The node checks are 0.09 h measured, unchanged.

**(d) Not portable:** nothing.

**Acceptance.** The family is ≤ 0.5 MiB.

### T6. RimArithmetic (771 files, 343.9 MiB; union only). Blocked on T0a and T0b.

**(a) Replacement.** No Python writes these files.
- In each `…TrimBlock*` module, the `both` table is the sum of `Adaptive.prune` (`Uniform2754RimArithmeticScaleAdaptivePrune.lean:9`), applied with:
  - `Reduced.fold` over the bank (`Uniform2754RimArithmeticDefReduced.lean:35`);
  - `quick` (`Uniform2754RimArithmeticFusionFast.lean:36`).
- The banks `a` are `compact p` (`Uniform2754RimArithmeticFusionCompact.lean:60`).
- `finalTable` is the sum over the block. The TrimTree modules sum the blocks.
- All of these are already recomputed and compared by `decide +kernel` (`pairSmall`, `sum_ok`, `a_eq`). That checking is the measured 3.49 CPU h of the TrimBlock modules.

**(b) Route E, or route W if T0b fails.** Avoid the following (measured, B1):
- K "lite": 2.6x per block, ~8 modules per block, about +3,000 files.
- K "bare": about 158 s per block at the importers, about +18 h.

**(c) Cost:** +0.1 to +1.5 h (estimated, from T0b's bounds). Route W: about +1.5 h (from the measured +44%).

**(d) Not portable:** the chosen rows `r`, which are search output (0.3% of bytes, about 1 MiB in total).

**Acceptance.** The family is ≤ 12 MiB and the added CPU ≤ +1.5 h. RimArithmetic is **not** in I2 final, so this matters only if the submission includes the CH20 terminal, warm or 2753 roots.

### T7. Small or optional

| Family | Files / MiB | Replacement | Route | Cost | Gain |
|---|---|---|---|---|---|
| TerminalMainTail | 1 / 0.69 | atoms recomputed | K | 117–167 s (measured) | 0.44 MiB; low value |
| Alias29Cost | 10 / 0.76 | `v` lists from a deterministic search, checked by `lev` | E | unknown | 0.7 MiB |
| CarrierSlackTable | 2 / 4.93 | only the derived columns (`tk`, `ordered2`, `booked`, already recomputed by `cellOk`) | K | ~0 | at most about 1 MiB |

The rest of CarrierSlackTable is input; see T8.

### T8. Not portable: keep as data

These families total about 28 MiB in the union. Every reason below is an input that comes from outside the Lean code.

| Family | Why it cannot be ported |
|---|---|
| ChainCompactStore (12 files, 11.06 MiB) and ChainCompact rows (69 files, 2.58 MiB) | C++ with a floating `R`: `frexp`/`ldexp` 12-bit mantissa round-up and a greedy shape dictionary with tolerances (`Uniform2754ChainCompactTemplate.py`, `…Archive.py`). Porting needs an exact reimplementation that reproduces the greedy choices. |
| CarrierSlack inputs, WorkerOrdered (75 files, 4.70 MiB), WorkerPrice (31 files, 2.81 MiB) | Built from CSV archives of exact decimals printed from floats (`CarrierStopCells.csv`, `…CarrierStopEnd.csv`), plus `rankterminal.bin` (6,241 float64 values). WorkerPrice also falls under S1. |
| Alias29End and Pin bundles (181 files, 3.73 MiB) | The source of the bank values was not traced. |
| WorkerProfileFit (523 files, 0.88 MiB) | Built from a mass CSV. S1 is withdrawn, so only merging helps for now. |

**Update from the recovery survey (`recovered/REPORT.md` on the CH24 working branch; in this repository [generators/recovered/REPORT.md](../generators/recovered/REPORT.md)).** Two inputs once listed as untraced are now traced, so these families may move from "keep as data" to "Lean-generated from a traced input":
- **Rate banks / Late decks (about 231 MB of banks).** They are generated by a 2.4 KB program already in the repo, `Uniform2754ChainPrefixProofAllDegrees.cpp`, from `ordinary.dat`. Dan is porting the kernel generator. If the trace of `ordinary.dat` succeeds, the deck inputs follow. Acceptance: one deck regenerated in Lean (kernel or `eval%`) equals the committed literal, with its CPU time recorded.
- **`pack_high_more` inputs.** They exist on the primary host, together with their writers (`high_cap_inputs.py`, `compute.cpp`, `high_moment_gen.py`). With S1 withdrawn they stay as data for now, but they are no longer untraced. Recommitting the inputs and writers makes them reproducible.

### T9. Merge modules for the 1,000-entry gate

The rules count every file and directory. In this plan there are 12,511 files and 98 directories in the union, and 5,435 files in I2 final.

**Merge rule.** Merge within a family, respecting the import graph: merge siblings or chains, not a module with its importer's importer.
- B1 measured that kernel memory is not released between declarations inside one module. So a merged module's peak can approach the sum of its parts' kernel growth.

**Estimates from `gg_merge.py`** (chunks of at most 1,800 CPU s and at most 6 MiB):

| Scope | Ideal | Memory adds up fully |
|---|---:|---:|
| I2 final | 70 files | 1,836 files |
| Union | 193 files | 4,690 files |

**Largest cuts:**

| Family | Today | Ideal | Pessimistic | Notes |
|---|---:|---:|---:|---|
| PairedLowRun | 920 | 5 | 174 | X modules back into their stage module, then one module per q |
| OrdinaryHistory | 568 | 4 | 27 | |
| Alias29 small misc | 488 | 2 | 205 | |
| mirror misc | 452 | 3 | 192 | |
| Transport | 419 | 3 | 200 | |
| Alias29Contacts | 399 | 3 | 197 | |
| PairedHigh | 368 | 3 | 104 | |
| WorkerProfile (union) | 523 | 1 | 13 | |
| RimArithmetic (union) | 771 | 10 | 293 | |

#### T9a. Merge pilot (do first; it decides T9's file count)

This one measurement decides where between the "Ideal" and "Memory adds up fully" columns the file count lands.

**What to build.** Two merged modules, each built alone with `lean -j1` under a 12 GiB cap, against the same dependency oleans as the unmerged originals:
1. **PairedLowRun stage.** `Run28B4` together with all of its X modules, in one file. Keep declaration order and keep imports outside the merge set.
2. **Small-module batch.** About 50 OrdinaryHistory modules that form a chain or sibling set in the import graph. Pick them with `gg_merge.py`.

**What to record**, for each merged module and for each of its unmerged parts:
- peak RSS (`/usr/bin/time -f %M`);
- CPU seconds;
- whether `#print axioms` still shows only the three standard axioms.

**Acceptance targets:**
- The merged module builds, with no change to any theorem statement or axiom set.
- `ratio = merged peak / max(individual peaks)` is reported for both merges.
  - At or below 1.5, plan T9 near the "Ideal" column.
  - At or above the sum of parts, plan near "Memory adds up fully".
  - In between, interpolate with `gg_merge.py --mem-ratio <ratio>`.
- Merged CPU is at most 1.1 times the sum of the parts' CPU, so merging adds no real time.
- Both merged modules peak at ≤ 11 GiB. If one does not, record the largest group that does. That is the chunk size T9 uses.

**Output.** Commit one row per merge to `gate_generators.csv` with these columns: family, parts, merged peak, max individual peak, sum of individual peaks, merged CPU, sum of CPU. Then rerun `gg_merge.py` with the measured ratio to give the planned T9 file counts.

**Acceptance for T9 as a whole.** I2 final at ≤ 950 files, with each module's peak ≤ 11 GiB, so that two concurrent jobs fit in 24 GiB.

**Measured, 18 Dec: plan against Linux peaks, not Darwin.**
- The verifier runs on Linux, and the inventory's Linux column is Darwin peaks scaled by a calibration factor, not measurements. Two direct Linux measurements (WSL, `lean -j1`, 12 GiB cap):
  - `Alias29ContactsPairGatherPool51`: 12.52 GiB, against 5.91 GiB in the inventory.
  - `Alias29ContactsPairGatherPool50`: out of memory at 12 GiB, against 6.35 GiB in the inventory.
- So the inventory understates Linux peaks by about half for these kernel-heavy modules, and some already exceed the 11 GiB per-module target before any merging.
- **Rule:** measure the kernel-heavy families on Linux before any T9 decision. Merge B (OrdinaryHistory: merged 7.16 GiB, largest part 6.93 GiB, ratio 1.034, CPU 21.7 s against 189.3 s for the parts) was measured on Linux. Merge A (PairedLowRun) is the kernel-heavy test, running on the primary host.
- With Merge B's ratio, `gg_merge.py --mem-ratio 1.034` plans **216 files for I2 final** and **922 for the union**.

**Measured, 18 Dec: both merge pilots.**

| Pilot | Host | Parts | Merged peak | Largest part | Ratio | Merged / sum of part peaks | Merged CPU / parts CPU | Model alpha |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| Merge B, OrdinaryHistory (light) | Linux | 50 | 7.16 GiB | 6.93 GiB | 1.034 | – | 21.7 / 189.3 s (0.11) | 0.0278 |
| Merge A, PairedLowRun 28B4 + X (kernel-heavy) | Darwin | 9 | 3.239 GiB | 2.764 GiB | 1.172 | 0.185 | 69.7 / 73.7 s (0.95) | 0.0427 |

- Merge A: 26 declarations before and after (20 theorems, 6 defs), dump files byte-identical, axioms identical (at most `propext`), no failures.
- Both ratios are far below the 1.5 threshold, so T9 is planned near the "Ideal" column. Kernel memory does accumulate inside a merged module, but only at 3 to 4 percent of the other parts' increments.
- Merging saves CPU in both pilots (imports are loaded once), so T9 does not add to the time gate.
- **Plan with the larger alpha (Merge A, 0.0427):** `gg_merge.py --mem-ratio 1.172 --mem-parts t9a/mergeA_parts.txt` gives **266 files for I2 final** and **1,075 for the union**. With Merge B's alpha it is 216 and 922. I2 final clears the 950 target by a factor of 3.5 either way. The union clears 1,000 only with the smaller alpha, so the union needs either the 3,600 s chunk size or a measured alpha for its own heavy families (RimArithmetic, ChainWarmProof).
- **Still open: Linux peaks.** Merge A was measured on Darwin only. For the two Pool modules the Linux peak is about 2.5 times the Darwin one (Pool51: 12.52 against 4.91 GiB; Pool50: above 12 GiB against 5.19 GiB), while for OrdinaryHistory the inventory's Linux column was right to 3 percent (6.93 measured against 6.70). So the factor is specific to some modules and the inventory cannot be trusted for them. The 11 GiB per-chunk cap in the planner is applied to inventory Linux peaks; 60 I2 final modules are already above it there.
- **Measured, 18 Dec, Linux, each alone at `-j1` under a 24 GiB cap:** `Alias29ContactsPairGatherPool50` peaks at 14.25 GiB (169 s wall, 159 s user) and `Alias29ContactsPairGatherPool51` at 12.54 GiB (142 s wall, 135 s user). Both exit 0 with `propext` only. Against the Darwin runs (5.19 and 4.91 GiB) the factors are 2.74 and 2.55. So both fit the 24 GiB verifier when run alone, but not next to each other (26.8 GiB) and not next to any module above about 9.5 GiB. Modules of this kind have to be scheduled alone, which costs one idle worker for their duration: 5.2 worker-minutes for these two.
- **Measured, 18 Dec: the LoadNN stage modules do not fit 24 GiB on Linux.** The verifier runs everything in one scope with `MemoryMax=24G` and no swap. Mapped oleans are charged to it but can be reclaimed; the anonymous heap cannot. Each row is one module alone, `lean -j1`, no swap, with `RssAnon` sampled every 2 s where given:

| Module | Cap | Result | Wall / user | Anonymous heap peak | Darwin record |
|---|---:|---|---:|---:|---:|
| `Uniform2754Load15Stage1` | 24 GiB | killed (cgroup OOM) | about 9 min | 23.64 GiB at the kill | 13.63 GiB |
| `Uniform2754Load15Stage1` | 29 GiB | exit 0 | 596 / 555 s | between 23.6 and 29 GiB (RSS 29.04, at the cap) | 13.63 GiB |
| `Uniform2754Load15Stage2` | 29 GiB | exit 0 | 507 / 454 s | 21.86 GiB (RSS 28.42) | – |
| `Uniform2754Load21Stage1` | 29 GiB | killed (cgroup OOM) | about 10 min | 28.54 GiB at the kill | 14.70 GiB |
| `Uniform2754Load21A` (dependency) | 24 GiB | exit 0 | 957 / 930 s | 2.24 GiB (RSS 8.90, of which 6.58 mapped) | 8.20 GiB |
| `Uniform2754Load15A` (dependency) | 24 GiB | exit 0 | 503 / 501 s | – (RSS 8.92) | 8.19 GiB |
| `Uniform2754Recover` (dependency) | 24 GiB | exit 0 | 87 / 57 s | – (RSS 10.58) | 8.25 GiB |

  - So at least two of the 56 LoadNN stage modules in I2 final cannot be checked by the verifier as they stand, and a third fits only if nearly all mapped oleans are evicted. The need grows with the load (15: 22 to 24+ GiB; 21: above 28.5 GiB). This is a blocker for the memory gate that no scheduling removes, on the family that also carries 5.4 CPU h of the time gate.
  - Darwin peaks are lower bounds only: macOS `time -l` leaves out compressed pages, so the Linux need is 1.7 to 2.7 times the Darwin record for heap-heavy modules, while modules whose RSS is mostly mapped oleans (the dependencies above) match within 15 percent.
  - For light modules about 6.6 GiB of the RSS is mapped oleans, not heap. The planner's 11 GiB per-chunk cap on RSS is therefore conservative for them and far too lenient for the heap-heavy ones. The quantity to budget is the anonymous heap.
  - Not measured (stopped on instruction): the other 53 LoadNN stages, `Alias29PortPairTab`, and the three `PairedLowRun…At64` modules (Darwin 10.0 to 12.8 GiB, so likely over 24 GiB too).
- **Next measurements, in order:** (1) done, above. (2) Linux peaks of the 60 I2 final modules the inventory puts above 11 GiB, plus the 20 with the largest Darwin peaks, each alone at `-j1`; this fixes how many modules must be scheduled alone and what that costs in wall time on 2 CPUs. (3) Merge A's merged module and its largest part on Linux, which needs the 99-module dependency closure built on a Linux host with more than 12 GiB.

## Order and expected result

| Order | Task | MiB after (I2 final) | Files (I2 final) | CPU h added | Basis |
|---:|---|---:|---:|---:|---|
| – | today | 131.95 | 5,435 | – | measured |
| 1 | S2 PairedHigh | 113.3 | +5 | +0.04 | measured |
| 2 | T0a, T0b, T0c (questions) | – | – | – | – |
| 3 | T1 PairedLowProfile | 63.1 | – | ±0.05 | measured profile, estimated consumers |
| 4 | T2 PairedLowRun | 24.6 | – | +0.1..0.6 | estimated |
| 5 | T3 + T4 | about 19 | – | ~0 | estimated |
| 6 | T9 merge | about 19 | 216..266 | below 0 (merging saves CPU) | both pilots measured; Linux peaks open |
| — | S1 massDP (withdrawn: CensusMass split per date, tables stay as data) | — | — | — | ruling 18 Dec |
| after T0b | T5, T6 (union only) | union 543 → about 87 | – | +0.1..1.5 | estimated |

For I2 final this gives about 19 MiB, under the 32 MiB cap, for +0.15 to +0.7 CPU h. That size assumes each ported family keeps only its non-literal text, plus about 1 MiB of masks and generator code.

**What remains open after these tasks:**
- The time gate. I2 final is 24.0 CPU h measured against 20. The heavy items are proof families (LoadNN 5.4 h, Alias29Check 4.9 h), not tables.
- **The memory gate on Linux, now the first blocker.** LoadNN stage modules need 22 to more than 28.5 GiB of heap each against the verifier's 24 GiB (measured, table above). They have to be split or restated so that each check stays well under 24 GiB before any other gate matters. The file gate is met on paper (216 to 266 files for I2 final).
