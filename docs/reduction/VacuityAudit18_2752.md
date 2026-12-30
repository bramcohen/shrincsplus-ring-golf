# Vacuity Audit 18 (`2,752`): the lower-search traversal on `opus-c1-traversal`

This note audits the statements of the heap traversal on branch
`bramcohen/opus-c1-traversal` at `6f0681be41`, which is not yet on `main`.
The scope:

* the H3–H5 phase rules (tip, row, resume, root row) and their interface
  (`Realizes`, `AtSeek`, `Here`, `Plain`);
* the search layer (`Books`, `rules_of`, `search_det`, `search_pair`);
* the start (`startSeek`, `start_pair`);
* the offer interface (`Outcome.stop`, `exit_sync`);
* the replay (`replay`, `replay_glue`, `end_unique`).

For every main statement, three questions were asked, as in
[VacuityAudit17_2752](VacuityAudit17_2752.md):

1. Can the hypotheses hold together on the real `SignerLog.image`?
2. Is the conclusion non-trivial, and is the step count or bound real?
3. Does each exit fit the next entry?

Three independent readers read the modules in parallel. Nothing was built
and no repository script was run. Code premises were checked against the
words of `SignLogCode2752.code` at base `0x1000`. Findings marked
"checked" were re-read against the source.

## Verdicts

| Verdict | Statements |
|---|---|
| VACUOUS | 1: `Books l Inv` as a budget interface (finding 1) |
| SUSPECT | 0 |
| CONDITIONAL | 8 |
| SOUND & NON-VACUOUS | the rest: every machine-side rule, determinism, the start, replay |

The machine side is sound. Every code premise is a proved
`CodeAt SignerLog.image …`, the step counts are real, and each exit
matches the next entry. The ledger side is where the problem is.

## Findings, most serious first

1. **No ledger-bounding invariant can satisfy `Books l Inv` (checked).**
   See `SignLogHeapSearchDet2752`, lines 61–79, and the same clauses in
   `Traverse.Rules`, lines 143–149.
   * `seekInv : ∀ H L, Inv H L → Inv H (L.add head)` keeps the heap fixed.
     `missInv` does the same with 2616 loop steps. `rootHit`, at
     `cu := H.top.cur`, does too, because `H.cursored H.top.cur = H`.
   * Iterating any of these gives `Inv H L → Inv H (L + n·head)` for
     every `n`.
   * `Inv` sees only `(Heap, Ledger)`, not the phase, so it cannot record
     that a head was already booked at this heap.
   * Hence no `Inv` with `Inv H L → L.steps ≤ B` exists unless `Inv H` is
     empty. The only instance in the tree is `books_true`
     (`Inv := True`), and the planned H9 instance (`heads ≤ 4A`, loops paid
     by Q/T/D) contradicts `Books` as stated.
   * Fix direction (inferred): put the invariant on `Config` (heap, phase,
     ledger), or restrict each clause to the configurations where its
     transition fires, for example `seekInv` only at a seek phase that
     moves on.
2. **No closed step bound exists in the layer.**
   * `Rules.search` has `L'` existential. At `Inv := True`, its clause
     `k + L.steps ≤ L'.steps` holds trivially.
   * `search_det` and `search_pair` do give a real bound,
     `(succ^[n] c).L.steps`, computed by the deterministic successor. But
     `n` is existential and no lemma caps that ledger.
   * `start_pair` (`SignLogHeapStartSeek2752`, lines 197–217) drops both
     step bounds and exports only the trace and the prefix.
   * A finite cap can be derived from the rank, since `remaining` is
     finite at `H₀`, the weight is at most 4, and the depth is at most
     `count`. It is not stated.
3. **`budget` and the allowances are not connected to the search.**
   * Nothing outside their own modules uses `budget`, `fixed_le`,
     `allowD_le`, `allowT_matched`, `allowT_le` or `root_match_paid`
     (`SignLogHeapBudget2752`, `RootAllowance`, `TwinAllowance`,
     `RootMatchCost`).
   * `SignLogHeapSchedule2752` is imported by nothing.
   * `budget` has no term for the 2616-step miss that `missInv` books.
     Its 320A + 40 + Q₀ + T₀ + D₀ is proved from hypotheses that nobody
     supplies.
4. **`Outcome.stop` rests on an open `trail` hypothesis (checked).**
   See `SignLogHeapRootOffer2752`, line 141.
   * Nothing in the tree produces `Trail p l pairs t` from a `RootHit` of
     the heap search.
   * A supplier must build the trail at count 0 too, because the
     hypothesis does not pass on `count s ≠ 0`.
   * It looks satisfiable: record children at +16/+20, `lists_low`, and
     addresses below 2^24.
   * `exit_sync` (line 163) needs `count s₁ = count s₂` and one status.
     `count` is read from 0xb2010, which is outside `Heap`/`Realizes`.
     `start_pair` discards the `Ready` facts that would carry it.
5. **`end_unique` does not apply to search ends (checked).**
   * `Endpoint` needs a cut state or a halt ECALL.
   * `matched_not_stop` and `miss_not_stop` (RootOffer, lines 45–51) prove
     that the matched and Miss pcs are not cut states.
   * `LogHeads.missPC l` (0x3dfc / 0x4910 / 0x5414:
     `addi x10,x0,0; ld x1,0(x3); ret`) is not the `missPC` inside
     `TargetStages.stop l` (0x142c / 0x143c / 0x8cd8). So a Miss end is a
     return point mid-run, and a consumer must continue from it. The
     shared name invites confusion.
   * Applying `end_unique` after `replay_glue` needs either a
     comparability lemma for two prefixes from one state, or the
     continuation to the real cut.
6. **Some costs are exact, others are bounds.**
   * Exact: `seekSteps` (5, 6, 10/15, 13/18), `full_plain` (1),
     `RowAt.run` (`4(rowEnd−c)+18`, or `4i+22` on a hit), `resume_row`
     (6), and `first_run` (`13 + 18·joins + 6`).
   * Bounds only: the tip rule, with `k ≤ drawSteps l + 7n + 30`, and the
     root row, with `k ≤ 27`. The plan's shape ("exact step count, a
     closed function of H") holds for neither of these two.
   * `RowAt.run` and `row_step` leave the choice between advance and hit
     existential. `RowAt.run_det` and `det_row_step` restore it as a
     function of the heap.
7. **The `Inv` clauses carry no side conditions.** `tipInv` quantifies
   over every `v` and `tw`, with no room or tip premise; `rowHit`,
   `resHit` and the root clauses quantify over every heap. A future `Inv`
   must be closed under these unconstrained moves. This tightens
   finding 1.
8. **Stale docstrings (cosmetic).**
   * `Traverse` (lines 32–34 and 137) still calls tip, row and resume
     "not yet in Lean".
   * `Measure` (line 23) lists weights 0/1/2/3; the code uses 1/1/2/3/4.
   * The notes "satisfiable with `Inv` always true" are accurate, but
     read as stronger than they are, given finding 1.

What is sound (verified):

* **Determinism.** `succ` and `queries` are functions of logical fields
  only. Each `det_*_step` reaches a realization of `succ c` with the
  trace exactly `queries c`. `RootHit.same` gets pair equality from
  `link_inj`, so it is genuine.
* **The start is not degenerate.** `startSeek` reaches
  `AtSeek l I H₀ t` from the real install run within
  `10 + 403 + 74·length l` steps. At `H₀`, active = 1, count > 1, and
  `seekCase` is `.descend`, so the search does not stop in zero steps.
  `shape_zero` proves `Shape l H₀ none`.
* **`Outcome` is a real dichotomy.** Miss needs active ≠ 1 at the
  return word; `RootHit` needs active = 1 at `matchedPC`. Both occur,
  and `H.veto` can become true, so both sides of `veto_iff` occur.
* **`replay` is a real condition.** `h₂` is free off the requests, the
  conclusion keeps the same `t`, `n` and `qs`, and `Prefix` cannot hold
  in zero steps from a cut state.
* **The edges match.** Seek → tip at `loc (seekPC l) 65`; tip →
  `AtResume` at word 18 with x8 = `recAddr active n`; resume →
  `RowAt H.popped t 0` at word 24; row → `AtSeek H.advanced` or
  `MatchAt` at `matchedPC`.
* **The measure decreases.** `lex3` strictly drops at every rule, and
  the booked ledger entries cover the proved step counts (head 18 ≥
  `seekSteps`; body 160+7n ≥ 7n+90; append 165+10b ≥ 10b+59; row 40+4n ≥
  4n+18).
* **The code premises hold on the image.** `seekPC` is 0x3954 / 0x4428
  / 0x4f2c (the `TopSeek.code` head). The Full word `0x22c0006f` is at
  `fullPC`. `resumePC` holds `portCode l`. The `beq x4,x6,+0x240`
  (`0x24620063`) is at 0x3ae0, 0x45f4 and 0x50f8.

## Statements

| Module | Main theorem / definition | Key hypotheses | Consumer at `6f0681be41` | Verdict |
|---|---|---|---|---|
| SignLogHeapWitness2752 | `Realizes`, `AtSeek`, `Realizes.congr` | definitions | built by `start_real` / `startSeek` | SOUND & NON-VACUOUS |
| SignLogHeapRuleSeek2752 | `Plain`, `Here`, `seek_rule`, `SeekEnd`, `full_plain`, readbacks | `AtSeek` | `seek_step`, `det_seek_step` | SOUND & NON-VACUOUS; `Plain` is fixed to `SignerLog.image` |
| SignLogHeapSeekRegs2752, Range, Rows, Ready | `seek_rule_regs`, `list_span`, `rows`, `Ready.read` | `AtSeek`, `j < count l`, `Ports` | row and tip rules, install | SOUND & NON-VACUOUS |
| SignLogHeapTip2752 | `first_run` (exactly `13 + 18·joins + 6`) | generic `CodeAt im`, discharged by `Seek.installed l` | SignLogInstaller2752 | SOUND & NON-VACUOUS |
| SignLogHeapRuleTip2752 (H3) | `TipAt`, `TipAt.resume`, `tip_step` | `Real … .tip`; `tipInv` | `rules_of`, `det_tip_step` | CONDITIONAL (`tipInv`; cost is a bound) |
| SignLogHeapTipDet2752 | `TipAt.words/answer/calls` | `TipAt` | `det_tip_step` | SOUND & NON-VACUOUS |
| SignLogHeapRuleRow2752 (H4) | `RowAt`, `RowAt.run`, `row_step` | `2 ≤ active`; `rowAdv`, `rowHit` | `rules_of`, `RowAt.run_det` | CONDITIONAL (`Inv`); machine part sound |
| SignLogHeapRuleResume2752 (H5) | `resume_row` (6 steps), `resume_step` | `AtResume`, `Shape (some n)`, `4 ≤ active`; `resAdv`, `resHit` | `rules_of`, `det_resume_step` | CONDITIONAL (`Inv`); machine part sound |
| SignLogHeapRootRow2752 | `RootAt.run`, `RootHit`, `root_row_step`, `root_resume_step` | `active = 1` or `< 4`; root `Inv` clauses; `offer` | `rules_of` | CONDITIONAL (`Inv`; `k ≤ 27`) |
| SignLogHeapSearchDet2752 | `Books`, `books_true` | 14 clauses with no side conditions | `books_true` at StartSeek:216 | VACUOUS as a budget interface (finding 1) |
| SignLogHeapSearchDet2752 | `search_det`, `search_pair`, `Outcome`, `Outcome.sync`, `RootHit.same`, `AtRootOffer`, `RealS` | `Books`, `AtSeek`, `Inv`, `Shape l H none` | `start_pair` (`search_det`: none) | SOUND & NON-VACUOUS for reachability and determinism; the step bound is CONDITIONAL (finding 2) |
| SignLogHeapRules2752, Traverse | `rules_of`, `search`, `Rules`, `Step`, `phases` | the ledger clauses, `offer` | `search`: none | phase rules discharged; the `search` step bound is trivial at `Inv := True` |
| SignLogHeapMeasure2752, DetRun, Rank, Shape | `Phases.run`, `DetPhases.pair`, `lex3_wf`, `remaining_*`, `Shape` | structure fields, active range | Traverse, SearchDet | SOUND & NON-VACUOUS |
| SignLogHeapRowDet2752, RootDet | `RowAt.run_det`, `firstHit_*`, `rootRest_row`, `link_inj` | `RowAt` | SearchDet | SOUND & NON-VACUOUS |
| SignLogHeapRuleMatch2752, MatchRun, ChildRun, ChildMiss, Append | `MatchAt.run` (≤ 7n+55), `run_root` (≤ 10b+59), `run_miss` (≤ 2616), `Appended.realizes` | `MatchAt` | Traverse, SearchDet | SOUND & NON-VACUOUS by statement (proof bodies not read line by line) |
| SignLogHeapBudget2752, RootAllowance, TwinAllowance, RootMatchCost, Schedule | `budget`, `fixed_le`, `allowD_le`, `allowT_le`, `root_match_paid`, `cap_sum` | arithmetic on the logical heap | none (finding 3) | CONDITIONAL, not connected |
| SignLogHeapFrames2752, Links, Read, Install, Installer | `run`, `installRow`, `Heap.readback`, `LogHeap.install` | pc facts by `decide` | `start_real` via `Ready` | SOUND (statements skimmed) |
| SignLogHeapStartSeek2752 | `Source`, `H₀`, `shape_zero`, `startSeek`, `start_pair` | `pc = resumePC l`, `x2 = 0x18d0`, `Source` | `start_pair`: none | SOUND & NON-VACUOUS; exports less than the next stage needs (findings 2 and 4) |
| SignLogHeapRootOffer2752 | `RootHit.jump/pair/veto_iff` | `RootHit` | `Outcome.stop` | SOUND & NON-VACUOUS |
| SignLogHeapRootOffer2752 | `Outcome.stop` | `trail` | none | CONDITIONAL (finding 4) |
| SignLogHeapRootOffer2752 | `exit_sync` | two exits, one status, `cnt`, `veto` | none | SOUND & NON-VACUOUS; `cnt` has no supplier |
| SignLogTraceReplay2752 | `replay`, `glue`, `replay_glue` | requests agree on their own queries | `replay_glue`: none | SOUND & NON-VACUOUS |
| SignLogTraceReplay2752 | `end_unique` | two prefixes to an `Endpoint` | none | SOUND; does not reach search ends (finding 5) |

## Side note: the capped image

On this branch, `images2752` is the failure-log signer
(`SignLogImage2752.sub_eq`). Its code is the new `SignLogCode2752`, in
which the word at 0x1454 is `0x00f00393` (`li x7,15`). Current `main`
(`9b2db0b09b`) still has `0x01a00393` (`li x7,26`) there. So finding 1 of
VacuityAudit17 (that `SignLogCapSlots2752` assumes code that is not on
main) closes when this branch lands.

## Not checked

* The proof bodies of the match, append and miss runs; only their
  statements and docstrings were read.
* Whether `x2 = 0x18d0` holds at the real stage entry. It is a
  hypothesis of `startSeek`, supplied by `open_ports`.
* The notes `SignLogAtRequestTraversal2752.md` and the installed-grid
  setup note, which are not in the tree at `6f0681be41`. Statements were
  checked against `TraversalCostPlan2752.md` and the module headers.
* Modules whose names are reserved to other lanes.
