# Vacuity Audit 17 (`2,752`): the four stacks landed on 29 December

This note audits four stacks that landed on `main` on 29 December. It
checks statements only. A clean build shows that the proofs check, but
not that the premises can be met or that the conclusions say anything.
For every public theorem and Prop-valued definition, three questions
were asked:

1. Can the premises hold together at the intended instantiation?
2. Is the conclusion non-trivial?
3. Does the statement fit its consumer?

Three independent readers read the stacks in parallel. Nothing was built
and no repository script was run. The two findings marked "checked" were
then re-verified against the source.

| Stack | Commit (modules) | Glob commit |
|---|---|---|
| layer1 | `0f2acd05d2` (7) | `6eba081d82` |
| walk-land1 | `a459175d03` (10) | — |
| retainedland | `c94b3e0c30` (35) | `d33b52a6e5` |
| sweepland | `add3be8681` (57) | — |

## Verdicts

| Verdict | Modules |
|---|---|
| VACUOUS | 0 |
| SUSPECT | 1 (`Uniform2752LargePortExit`, a fit issue only) |
| CONDITIONAL | 13 |
| SOUND & NON-VACUOUS | 95 |

No statement is vacuous. The most serious finding is about fit: the two
capped signer modules of layer1 assume code words that main's
`SignerLog.image` does not contain (finding 1).

## Findings, most serious first

1. **The capped retry code is not on main (checked).** In
   `SignLogCapSlots2752`, `slot_steps` (line 26) and `slot_more` (line 50)
   assume `CodeAt im 0x1450 retryCode`, where `retryCode` is
   `[0x00813303, 0x00f00393, 0xf0737ae3, 0xd71ff06f]`. That word list
   loads 15 into x7 (`li x7,15`). Words 276–279 of main's
   `SignLogImage2752.code` are `0x00813303 0x01a00393 0xf0737ae3
   0xd71ff06f`, which loads 26 (`li x7,26`). No other file on main
   contains `0x00f00393`. The lemmas are true only of the capped image,
   which has not landed. `SignLogCapTermination2752` has the same scope:
   its 15 slots and its step `2^21` describe the capped image. Neither
   module is false; both wait on the cap landing in `SignLogCode2752` /
   `SignLogImage2752`.
2. **`heavy_of_retained` is conditional, and nothing supplies or
   consumes it** (`Uniform2752LargeRetained`, lines 20–33). Its
   conclusion is exactly `hH1`. All four hypotheses (`sweepRetained`,
   `firstRetained`, `middleRetained`, `finalDate`) are probability
   estimates with paper support only (RetainedH12752.md,
   Uniform2754WorkerThreeRetainedH12752.md). The necessary conditions that
   can be tested hold:
   * `W·sweepCharge ≤ sweepTicks` on all 78 sweep rows;
   * `W·spillS ≤ firstPrice` on all 51 first rows.

   The room is tight by construction. The least room is 0.020 ticks for
   the sweep at (16, 48), 0.031 for the first rows at (16, 41), 0.033 for
   the middle rows at (16, 36) and 0.041 for the final rows at (16, 34, 43).
3. **The date-37 mismatch is a fit problem, not a satisfiability problem
   (checked).** The coverage map reported this as a failed H3 proof; that
   is corrected here. Exactly four of the 408 row ceilings in
   HighTerminal2752 §5 exceed `dateCap`: (16, 40) 773 > 770, (32, 39)
   2593 > 2589, (32, 40) 1062 > 1051 and (32, 41) 420 > 417.
   * `dateCap` is not what is wrong. It is the cell sum of the nine
     `deep_final.py` ceilings. DeepFinal §§4–5 bounds it cell by cell,
     and both RetainedH1 notes report all 408 sums equal to `dateCap`
     with positive room.
   * The HighTerminal table is a different bound, with a smaller total
     (108,970,753 against 114,961,936). It can feed `finalDate` only
     through `LargePort.heavy` with its own `Prices`, not through
     `heavy_of_retained`.
4. **The sweep donor stack does not yet reach `sweepRetained`.** All 57
   `Uniform2752LargeSweep*` modules are generic lemmas in
   `LargePort.Donor`. None of them mentions `prob`, `Event.regular`,
   `sweepAllowed`, `sweepCharge`, `sweepTicks`, `W`, `Bucket` or
   `Ticket`, and nothing outside the 57 imports them. Three pieces are
   missing:
   * the identification of `prob (i+1) (regular ∧ sweepAllowed …)` with
     `event_price`'s abstract sum over label tapes;
   * every concrete object (`X`, the roots, `Markers`, `A`, `P`, `M`);
   * the comparison with `sweepTicks`.

   The four leaves (`Event`, `Active`, `Fresh`, `Sources`) are not
   joined to each other either. `event_price`'s `estimate`, `ok`, `price`
   and `select` each have a provider elsewhere in the stack, but no
   theorem discharges them together.
5. **The sweep donor stack has an unchecked fixed point and a
   coefficient mismatch.**
   * `event_price.price` (`Event:16`) needs `P y ≥ b y + Σ a·edge`, while
     `active_acquire.localMax` (`Active:26`) needs `P x ≤ r/2048`, and
     `lagProcess` sets `b y ≥ |L|/2048`. Whether `∏H·∏P` then lands under
     `sweepTicks` is never checked.
   * `active_acquire` assumes `v.coeff ≤ s.coeff` (`Active:25`), but
     `Markers.cover` (`Cover:48`) proves the cover lower bound only for
     `s.coeff`. When a slot omits sites, the cover of `v.coeff` is
     unproved.
   * `active_price.hm : 0 < s.V r d ∅` (`Rates:38`) fails for a slot
     with no positive-weight short site.
   * `Markers.full`, together with `big.card = 5`, forces exactly five
     big sites.
6. **`ExitChange` certifies nothing about the exit saving** (SUSPECT, fit
   only). In `Uniform2752LargePortExit` (lines 48–52), `charges`
   quantifies v, x, y and z existentially, with no link to any
   probability or price. `LargeDirect` (lines 21–22) takes the deductions
   by definition and never uses `firstCap`, `middleCap` or `ExitChange`.
   The (32, 29) saving therefore lives entirely inside `firstRetained` and
   `middleRetained`. The constants are consistent: 1,518,252.32 and
   29,459.29.
7. **`phi0` is not the first-pass cycle bound**
   (`SignLogHT3WalkPotential2752`, `phi0_eq` line 140). `phi0 =
   685,593,058` bounds Φ only. The note's run bound, μ₀ = 697,589,458, adds
   `200·Σ(stepCap − STEP)`, the partner term Ψ and 200 per seek, and none
   of that is in Lean. No landed theorem links an event's cost to a drop
   in `phi`. The Lean plan's `Walk.Inv`, `Walk.event` and `Walk.run` are
   not landed, and there is no heap lemma for the STEP advance.
8. **Missing cell tables and an inert allowance.**
   * `generators/large_date_caps.py` and `generators/large_original_caps.py`,
     which `Uniform2752LargeDateCaps` and `Uniform2752LargeOriginalCaps`
     cite, are not in the tree. The per-cell values are printed in no
     note. `decide +kernel` pins only the per-date and total sums.
   * The 303,597-tick first-spill allowance of `LargePort.heavy` does
     nothing on this route: `A := keepAll`, so `Pr[¬A] = 0`. The budget is
     consistent and nothing is counted twice, since 390,492,639 =
     390,189,042 + 303,597.

## Part I: layer1 (`0f2acd05d2`)

| Module | Main theorem / definition | Key hypotheses | Consumer on main | Verdict |
|---|---|---|---|---|
| SignAddressStages2752 | `AddressStages.replay`, `rowsCover`, `Regions` | `Regions` (each tree's queries in `C ∪ R k p`, no message answers); `rows` for every ready state | none; `RowsCover2752` is not built through it | CONDITIONAL: `Regions` and `rows` are named inputs. `replay` matches `ReplayFacts` field by field. `Regions.top` needs `R 3 p` to depend only on the top index (as does `ReplayFacts.loc3`) |
| SignHT0Rows (edit) | `table_run_in`, restated `table_run_at` | `CodeAt im pc (tableCode n rs)`, `x13`, `n + rs.length ≤ 9` | old names unchanged; `table_run_in` unused | SOUND & NON-VACUOUS (generalises from `image` to any `im`) |
| SignLogCapSlots2752 | `slot_steps`, `slot_more` | `CodeAt im 0x1450 retryCode` (li x7,15), `mem[0x18d8] < 15` | none (the 26-slot twin is `SignLogJoin2752.slot_steps'`) | CONDITIONAL: the code premise is false for main's image (finding 1) |
| SignLogCapTermination2752 | `Loop.close`, `Local.close`, `Local.terminates`, `termination` | `Local s h x`: an entry segment ≤ 650000 blocks / 4415500000 cycles, plus `Loop` | none | CONDITIONAL: every machine fact is an input. `Active i j` is `j < 15 ∧ i + 2^21·j < 2^25`. The induction starts at `i = 0` with `2^25` steps, so it is not zero-step. The reject at 0x136c is satisfiable. Totals: 139,844,304 blocks, 67,017,582,400 cycles |
| SignLogExitLink2752 | `ExitLink`, `Succeeds`, `ExitLink.success` | `Steps`, or an ECALL with `x5 = 0` and valid hash arguments | none | SOUND & NON-VACUOUS (`ExitLink.refl` is trivial by design) |
| SignLogPackControl2752 | `Safe`, `allowed`, `Safe.next` | `Safe s`, `allowed s.pc m`, `m.exec s = some t` | none | SOUND & NON-VACUOUS; satisfiable on `SignerLog.image` (0x74a8 is `jal x1, 0x621c`). `allowed` for the 492 strip instructions is not proved |
| SignStoreOwnerRow (edit) | `splitCodeOn`, `Row.run_trace_on` | `CodeAt im p (r.code (2*i))`, `Cursor i s`, `0 < i`, `2*i ≤ 128` | old names unchanged; `_on` unused | SOUND & NON-VACUOUS (generalisation) |

## Part II: walk-land1 (`a459175d03`)

| Module | Main theorem / definition | Key hypotheses | Consumer | Verdict |
|---|---|---|---|---|
| SignLogHT3WalkDescend2752 | `descend_join`, `descend_root` | `CodeAt im b TopSeek.code`, `x4 = frame j`, `x7 = 0`, END < LIMIT | Heap (imports only) | SOUND & NON-VACUOUS; the code premise holds on main at 0x5a3c |
| SignLogHT3WalkDraw2752 | `draw_scan` | pc, `x7 = 0`, spans, `limit = x16 + 32m` | none | SOUND & NON-VACUOUS; `m = 0` gives the exhausted exit in 11 steps |
| SignLogHT3WalkHeap2752 | `Shape`, `Heap`, `Heap.static`, `Heap.tip_inputs` | `Shape r M`, `Heap …`, `Ports`, `412 ≤ j < 824`, `c j < cap j` | Store, Pair | CONDITIONAL: `Shape` has no instance. It is consistent with the generator (META 0x92000, LISTS 0xc0000, 59,570 records). Two of its fields are unconfirmed: LEFT = 0 at tips, and `Fits (M j)`, which needs `2^64 % M j < 256` |
| SignLogHT3WalkInsert2752 | `tip_saved`, `pair_saved`, `then_twins` | `TipReady` / `PairReady`, `Space`, `Fits m`, `TopTwins.Layout` | Tip, Pair | SOUND & NON-VACUOUS (twin scan `≤ 7n+8`) |
| SignLogHT3WalkPair2752 | `pair_insert`, `Heap.store_inputs`, `Heap.after_cursor` | hash code at `base`, twins at `base+308`, `2 ≤ j < 824` | none | SOUND & NON-VACUOUS; `store_inputs` supplies `pair_insert` |
| SignLogHT3WalkPotential2752 | `cap`, `phi`, `phi_record`, `phi_step`, `phi_le`, `phi0_eq` | `c j < cap j` or `st j < stepCap j` | Heap (`cap` only) | SOUND & NON-VACUOUS; `cap` equals the generator's `ROWS[3]`. For fit, see finding 7 |
| SignLogHT3WalkRecords2752 | `Lists`, `Records`, `source_mem`, `readable` | `Lists s`, `Records s`, record registers | Descend (`frame`) | SOUND & NON-VACUOUS (image-free) |
| SignLogHT3WalkScan2752 | `scan_loop` | pc, `x22 = x16 + 32m`, readable slots | Draw | SOUND & NON-VACUOUS |
| SignLogHT3WalkStore2752 | `Store`, `store_mem`, `Heap.after_store` | `Heap`, `Shape`, `2 ≤ j < 824`, `Store …` | Pair | SOUND & NON-VACUOUS |
| SignLogHT3WalkTip2752 | `same_view`, `saved_layout`, `tip_event` | seek at `b`, hash at `loc b 65`, twins at +308, `TipReady`, `Space` | Heap | SOUND & NON-VACUOUS; the three code premises hold together on main (0x5a3c, 0x5b40, 0x5c74) |

## Part III: retainedland (`c94b3e0c30`)

All 35 sources are byte-identical to `b25a597423`, the revision that
Uniform2754WorkerThreeRetainedH12752.md audited. The weights reproduce
`spill_rows` at 303,596.062 and `spillTotal` at 21,241.18 ≤ 21,242.

| Module | Main theorem / definition | Key hypotheses | Consumer / producer | Verdict |
|---|---|---|---|---|
| Uniform2752LargeRetained | `heavy_of_retained` (= `hH1`) | `sweepRetained`, `firstRetained`, `middleRetained`, `finalDate` | none either way | CONDITIONAL (finding 2) |
| Uniform2752LargeDirect | `Pointwise`, `direct`, `heavy_of_pointwise` | four pointwise fields; `firstPrice`, `midPrice` via `revised` | LargeRetained; `physical_direct` by `le_rfl` | CONDITIONAL; all content is in `Pointwise` |
| Uniform2752LargePort | `Physical`, `Arithmetic`, `heavy` | one `Prices` table, ten arithmetic fields | LargeDirect; feeds `hH1_of_inputs` with `A := keepAll` | CONDITIONAL; 388,974,387 ≤ 390,189,042 and 9,256,927 + 21,242 ≤ 9,286,386 |
| Uniform2752LargePortExit | `revised_sum`, `ExitChange`, `replaceSum`, `firstCap`, `middleCap` | `ExitChange …` | only `revised`, `revised_sum` | SUSPECT, fit only (finding 6) |
| Uniform2752LargePortSpill | `middleSpill`, `spillTotal ≤ 21242`, `spillCap` | none | `arithmetic_direct` | SOUND & NON-VACUOUS |
| Uniform2752LargePortTotals | `sweepTicks`, `sweepCaps`, `dateTicks`, `finalCap` | row-wise comparisons | LargeDirect, LargeDateCaps | SOUND & NON-VACUOUS; list lengths match the live ranges |
| Uniform2752LargeDateCaps | `dateCap`, `dateBounds` | `last p k q j ≤ dateCap` on 408 cells | `arithmetic_direct` | SOUND & NON-VACUOUS (findings 3 and 8) |
| Uniform2752LargeOriginalCaps | `firstOriginal_sum`, `middleOriginal_sum` | none | LargeDirect | SOUND & NON-VACUOUS (generator absent, finding 8) |
| Uniform2752MarkedCaps | `capped_early`, `capped_sweep` | `localCap`, `budget` | none | CONDITIONAL (witness: `price e :=` the left side); `capped_sweep` is fixed to the eight endpoints |
| Uniform2752MarkedPartition | `partition`, `date_partition`, `capped_middle` | `localCap`, `budget` | `partition` → MarkedCaps | SOUND (`partition`); CONDITIONAL (`capped_middle`) |
| Uniform2752MarkedMiddle | `Tests`, `allowed`, `Counts`, `exceptional`, `unrestricted` | `Counts k c` | `unrestricted` used by `heavy_of_retained` | SOUND & NON-VACUOUS |
| Uniform2752MarkedPhysical | `physical`, `physical_counts` | none | Early, Sweep, Partition, LargeRetained | SOUND & NON-VACUOUS |
| Uniform2752MarkedEarly, MarkedSweep | `early_unrestricted`, `sweep_unrestricted`, `sweepAllowed`, `sweepCharge` | `Counts`, scheduled bounds | `heavy_of_retained` | SOUND & NON-VACUOUS; thresholds 30/16/13/15 match the notes |
| Uniform2752MarkedCenters, Tickets, Spill, Overlap, Tail | `center_price`, `marked_ticket_spill`, `marked_spill`, `one_witness`, `marked_tail` | marginal rates, joint subset prices, covers | `exceptional` chain | SOUND & NON-VACUOUS |
| Uniform2752MarkedBand, Resolve, Joint, Parents, Visits, Draw, Sites, Arrival, Block | `band_split`, `resolution`, `boundary_rate`, `four_rate`, `visit_rate`, `site_rate`, `site_count`, `arrival_rate`, `block_rate` | first-date uniqueness, `Authentic`, ceiling gaps | `physical_counts` chain | SOUND & NON-VACUOUS |
| Uniform2752MarkedExits, Peak, Brackets, Flow, Run, Labels, Survivors | `bracket`, `peak_bracket`, `bracket_sum`, `flow`, `central_run`, `arrivals_eq`, `exit_balance` | retention predicate, adjacency | `partition` and `atPeak` chain; `peak_le`, Brackets and `adjusted_eq` unused | SOUND & NON-VACUOUS; the bounds 29 and 33 check by hand |

## Part IV: sweepland (`add3be8681`)

There is no `sorry`, `axiom` or `native_decide` in the 57 modules.
Groups of generic lemmas are on one row each.

| Modules | Main theorems | Key hypotheses | Consumer | Verdict |
|---|---|---|---|---|
| Moment, Removal, Difference, Cumulant, Compare, Permutation, Expansion, Short, Selection, Selected | `chosen_moment`, `weighted_raw`, `exact_sum`, `short_acquire`, `selection_all` | mostly equalities; `selection_all` needs positivity and rounding facts | Slot, Rates, Cover | SOUND & NON-VACUOUS |
| Donor, Tails, Residual, Split, Decode, Charge, Step, Group, Matching, Prices, Subset, Partial, Prefix, Reuse, Records, Reachable, Overwrite, Chronology, Numbered, Flat, Labels | `eliminate`, `direct_split`, `matching_bound`, `prefix_bound`, `chronological_bound`, `flat_le`, `labels_cover` | nonnegativity, `distinct`, `outward`, disjointness, `certified`, `legal`, `chronological` | Joined, Event, Chain | SOUND & NON-VACUOUS; met by the `History` / `lagVisit` construction |
| Lag | `lag_bound`, `lag_probability` | none | Process | SOUND & NON-VACUOUS |
| Process, History, Joined, Whole | `lagProcess`, `visits_order`, `records_price`, `mass_cover`, `covered_of_order` | budget bounds, stamps, `covered` | Event | SOUND & NON-VACUOUS; `lagProcess` inhabits `RecordProcess`, but nothing uses it |
| Event | `event_price` | `price`, `select`, `ok`, `terminal`, `outside`, `estimate` | none | CONDITIONAL: each hypothesis has a provider in the stack, but none is discharged (findings 4 and 5) |
| Tape, Chain | `tape_total`, `chain_price`, `witnessed_labels` | suffix agreement, `followsTape`, `hit`, `cost` | Fresh | SOUND & NON-VACUOUS |
| Fresh | `freshRate`, `labelBudget`, `first_witness` | `omitSite < width`, `dst < 2049`, `TapeCap … (1/(width-1))` | none | CONDITIONAL: fine for width ≥ 2, degenerate at width 1 |
| Frame, Exit, Guard, Incoming, Window, Grid, Aligned, Rows, Outer, Band, Ordinary, Pair | `frame_miss`, `exit_lag`, `guard_miss`, `weighted_pair`, `suffix_upper`, `marker_sum`, `aligned_strip`, `price_rows`, `physical_cost`, `placed_band`, `normal_min`, `physical_pair` | residues mod 2049, `512 ≤ z ≤ 1537`, lag floors, injectivity | Sources, Pair | SOUND & NON-VACUOUS; index arithmetic and the Incoming constants checked by hand |
| Sources | `source_price`, `tableBound`, `source_total` | `target`, `tableBound p s dst guard A pos M` | none | CONDITIONAL: `tableBound` is a finitely checkable hypothesis with no instance |
| Rates, Slot, Cover | `active_price`, `large_cost`, `Markers.cover` | positivity, rounding, `big.card = 5` | Active | SOUND & NON-VACUOUS (shape limits, finding 5) |
| Active | `active_acquire` (= `event_price.select`) | `active_price` inputs, `v.coeff ≤ s.coeff`, `localMax`, `income`, `out` | none | CONDITIONAL: satisfiable at `v.coeff = s.coeff`; needs a positive-weight short site and exactly five big sites |

## Not checked

* The internals of `TopHash.TipReady`, `PairReady` and `Ports`,
  `TopTwins.Layout` and `TopSeek.Write`. These were taken as defined in
  their own modules.
* Modules whose names are reserved to other lanes.
* The probability estimates themselves (finding 2). Grading their notes
  is the job of [WrittenCoverage2752](WrittenCoverage2752.md).
