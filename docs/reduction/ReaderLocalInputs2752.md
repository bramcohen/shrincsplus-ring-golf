# Local inputs to the reader proofs at 2,752

Source audit of [the measure recheck](ReaderMeasureRecheck2752.md),
[its final correction](ReaderMeasureFinal2752.md), [the R9 recheck](ReaderR9Recheck2752.md)
and ReaderPopulationGates2752 at `297b9de89`. Main snapshot `f36e6c7c9`.
Names below are searchable declaration names or projections. Branch hashes locate
source, with no claim about queue results or current assignments. A **premise**
is something the physical instance must still supply, even when the implication
from it is a theorem. The numbering follows [Measure](ReaderMeasureProof2752.md)
and [R9](ReaderR9Proof2752.md).

## Image check before specializing either proof

On main `Images2752.images2752` uses `Signer.image` (72,816 bytes).
`SignLogImage2752` gives `SignerLog.sub` (72,984 bytes), `key_same`,
`verify_same`, `sizes_same` and `sign_eq`. The `same` input of
`LogReader.ofRecord` is impossible here. Congruence on the sign byte
length would give 72816 = 72984. The common size result does not imply
equality of the sign programs. The 26-slot log is itself distinct from
the 80-substitution cap image (`9c1dd1ff6`, `bramcohen/w10-capsplit`, digest prefix
`eb9d8170`). Instantiate all results against one final root. In particular,
`LogCap.Active`, the moving limit and `Local.run` / `terminates` in
SignLogCapTermination2752 do not change the definition of the sign image.

## Measure §1 and §2 — domain, common rows and owner replay

* **Main, domain.** Uniform2752ReaderLog has `logDomain`, `log_book_sub`,
  `log_domain_sub`. ReaderIssueDomain2752 has `exists_issue_domain`.
  Uniform2752PlayerPathPolicy supplies `Form`, `Coef`, `Salt`, `Bottom`,
  `unframed`. Uniform2752MaskOwnerWitness gives `deep_class`,
  `deep_row_none`, `deep_classes_none`. Uniform2754CallsAddress gives
  `Ring.unique`, `Root.unique`. Use `clsK (classifyQuery q)`.
* **Main, headers.** In Uniform2752ReaderPhysicalHeader use `position_inj`,
  `fits_unique`, `unary_ok`, `quarter_ok`, `quarter_excludes`. In the
  sibling Kinds, Remainder and Cells modules use `ring_inj`, `separate`,
  `q_test`, `m_test`, `recorded_ring`, `malformed_unary`, `recorded_shape`,
  `upper_shape`, `apart`. ReaderMiddleGate2752 supplies `mdecode_live`,
  `mdecode_deleted`, `gate_deleted`, `deleted_background`, `deleted_T0`.
  ReaderUpperCells2752 has `gateAt_upper`, `tableword_upper`.
  **Premise.** Assemble the eight disjoint physical classes on the enlarged
  domain including unused payloads. Permute only valid quarter pairs, leaving
  malformed cells (e.g. nonce 5) fixed. Identify inactive genuine cells.
* **R1, common-request lemma 3.3.** Main has the witness congruences
  `W_congr` in MaskUpperWitness and MaskOwnerWitness, `endpoint_fixed`,
  `tau_fixed`, `top_fixed` in ReaderEndpoints and the isolated calls
  `Ut₀`, `Us₀`, `Ub₀`, `Uo₀`, `nb_install` in ReaderRowsLog (all with
  Uniform2752 prefix). Branch `bramcohen/b1-prep` `24322b5aa` has `invocation_unique`
  and a row view with `fixed_top`, `fixed_suffix`, `fixed_branch`, `fixed_leaf`.
  **Premise.** Two completed upper calls agreeing on the intersection of
  their requests must have identical requests, result and opponent for the
  same row data. Prove quotient-only access to position, initialized list
  reads below END and independence from field writes, across visits. Then
  transfer to the successful cylinder for *every* witness. A fixed invocation
  or a single chosen witness is insufficient. See paper work at `b4dd52192`
  and ReaderCappedRowsProof at `4d6de39d8`.
* **Owner cache.** Branch `bramcohen/w2-r3-demand` `488133658` gives `productive`,
  `rows_supply`, `supply` and ReaderIssueMenu2752's `hit`, `preserve`,
  `fill`, `warm`, `quarter`, `after_two`, `half`, `rootWords`, `rootQuery`,
  `requests`. ReaderIssueLiveCache at `fcc68d1de` has `QStep.keep`,
  `coldHalf`. SignLogCapMenuComplete2752 at `663ddc600` gives `menuPrefix`,
  `tipPrefix` under entry, frozen-memory and cache hypotheses.
  **Premise.** Realize these hypotheses through pauses and resumes and prove
  projected replay under changing labels, including owner rebasing. At each
  64-byte slot distinguish completion (+56) from partial writes, preserve
  half links (+16/20) before testing hits and save quarter links (+48/52)
  even on quarter hits. Select by saved ancestry and first completion,
  holding half degree zero fixed. Preserve root, heap, query movement,
  collisions and all unexamined cells with the correct unequal lift weights.
* **Gate obligations.** Main Uniform2752CoupledMiddle gives `MData.dec_enc`,
  `skip_hit`. ReaderGateDisj2752 proves `fams4_disj` and provides
  `GridData.gate`, `hQ_of_tw`, `cw_of_tw`, `hR_of_tw`, `hU_of_tw`.
  Uniform2752ReaderPhysicalGates proves `disjoint`, `clear`, `tests`,
  and PhysicalSite constructs `gd`. **Premise.** Instantiate `Data.selected`,
  `fixedIn`, `different`, `unique`, `live` (VarSel, FixedIn, ValOut,
  UniqueM, PhysLive) and concrete release and hiding. In particular
  `physical` returns `d.live` directly.

## Measure §§3–5 and R9 §§0–1 — placement and common population

1. **R7 §2.** Main Uniform2752ReaderSchedule gives `placed_tp`, `stable`,
   `sum_placeUpTo` for a schedule with `reads`. ReaderProgram gives
   `kth_agree`, `kth_eq_of_agree`, `kth_cls`, `ofGood`. ReaderPlaceLayers
   has `cls_step`, `cls_prfL`, `good_all`, `allSched_n`, `allSched_tp`,
   `all_placed`, `placed_off_chain`, `placed_offer`. ReaderPhysicalSchedule
   gives `finiteSchedule`, `placed_extension`, `placed_sum`, `placed_fibre`.
   On `bramcohen/b1-prep`, `5e7db403b` and `b5a5d0081` give `tp_form`, `tp_link`,
   `tp_link_placed`, `tp_index`. See also `placed_block` at `e07ee69f7`
   and `compose_tp`, `compose_placed`, `placed_prf` at `569432c2d`.
   **Premise.** Prove exact `tp k = P k` in ReaderPhysicalPlaces §2 and
   identify secret-independent distinguished cells. The conclusion of
   `tp_index` existentially quantifies `ends` and `n`. Index and noninitial
   link alone leave the coefficient-derived start, earlier endpoints and
   paired operand undetermined.
2. **Fixed point.** Main ReaderPlace2752 has `Place`, `placeT`,
   `place_placeT`, `ReaderGateP.ofPlaced`. Uniform2752ReaderPhysicalFill
   gives `installed_read`, `off_free`, `placed`, `coordinates` from
   `Installed`. **Premise.** Prove its `deep`, `gates`, `rest`, `genuine`
   for the same installed table, with distinguished second operand zero,
   matching extras frozen, unprescribed cells and extension off D.
   For R9 §0 the proposed `ReaderGateP.toOff` is a record construction.
   Use reflexivity for hN, place.1 for hD, the four GateDisj consequences
   above, rest for hT and identity for hI, or stay on the P route.
3. **R4, CM, PM, FF.** Main has `Fresh.raw_ev` (Uniform2754TransportBottomDriverOuterRawLaw),
   `Leaves.Represents`, `mass`, `ev_eq`, `Tags`, `rect`, `xi_none_of_live`,
   `expect` (Uniform2752ReaderPreparation), `tag_total`, `prepared_comparison`,
   `source_average`, `prepared_top` (ReaderTags) and `exchange_fill`,
   `exchange_sum`, `exchange_mixture` (ReaderExchange). Branch `bramcohen/b1-completion`
   `9f32b6531` adds `installed_bind`, `rawRep`, `tapeRep`, `places_base`,
   `places_reader`, `places_split`, `key_law`, `atom_count`, `dst_injective`,
   `dst_spec`, `source_factor`, `completed_count`, `count_compare`.
   **Premise.** Instantiate one physical population. Force the three
   adaptive key replies in stage order, restore unused payloads, group
   coincident selectors and prove live support and tag mass. Establish
   common exterior and usability by the all-witness partition. Choose
   completion indices before the tape. Retain ρ through exchange, fix
   prescriptions in fine fibres, sum free-word and suffix counts to the
   schedule class, and leave unusable copies unchanged. The destination
   marginal for deleting a tuple must include those copies.
4. **R10.** Main ReaderLiveFees2752 gives `fibre_hits`. Under Uniform2752Reader
   see StepLaw `law_count`, StepFibres `fibre_count`, `fibre_steps`, WordLaw
   `word_count`, DeepLaw `miss_test`, `deep_law`, SideLaw `quarter_law`,
   `interior_law`, `field_law`, MiddleLaw `middle_count`, `middle_steps`,
   InputLaw `start_count`, `input_count`, `input_steps`. AltField has
   `start_wise`. **Premise.** Realize eligibility before guessing and
   replay each physical service prefix including cache and sign grants.
   For D₀ exclude an earlier available producer by closure and handle
   empty seed replies. For M use projected replay above. For A move the
   previous step with its address, with st+2 < W and last producer W−2.
   For starts sum raw representatives *before* varying the group
   (layer, tree, leaf / 12) across columns. Show at most 2g prior distinct
   points and freshness of 22·(leaf % 12)+column+1 by ordered observations.
   Fixing the unpacked layout fixes the guess.

## R9 §§2–3 — launches, writes and release

The R9 branch below is `bramcohen/gemini-w14-r9` at `23348c9ae`. Its grid results use
the baseline image. A cap-local theorem over `SignerLog.sub` requires an
explicit image and parameter reconciliation before it can fill those slots.

* **§2.1.** Main Uniform2752KeygenPrefix proves `KeygenFloor.hkg`
  (380724). ReaderSupply2752 has `step_len`, `step_det`, `real_suffix`,
  `run_suffix`, `suffix_eq`, `prefix_agree`, `earliestI_launch`,
  `signSplitKG_launch`, `descentK_reader`. R9 branch ReaderIssueLog2752
  (`8437fc363`) gives `replayCore_seen_of_read`, `replayCore_signed_empty`,
  `player_eval_win`, `pad_real_done`, `paddedLen_le_calls`,
  `priced_real_done`. **Premise.** Prove F (at least 3217187 calls per
  successful issue) on the actual sign trace, including first fill, then
  supply the per-issue lower bound, padding room and Clear inside Fits.
  SignLogFirstFill2752 and `dfe8adc36` are paper evidence.
* **§2.2.** Main SignGateCode has `copy_at` (scan entry 0x1238) and
  `salt_at` (0x123c), SignLogRoute2752 has `copy_at'`, `salt_at'`,
  `route`. **Premise.** Recover the actual scan and earliest inactive
  issue with the same preceding real history, using `prefix_agree` at the
  sign. Construct hIL from that replay. ILaunch alone does not give Clear.
* **§2.3, selection.** Main has SignLogKeys2752 `hit_iff`, `replay`,
  SignLogWrite `Both.record`, SkipRun `rejected`, Refusal `Row.returns`,
  and cap-side `caller_zero`, `caller_four`, `slot_steps`, `returned_limit`.
  R9 branch ReaderLastWriter2752 (`1fb1ab869`) gives `diff_sign_iff`,
  `not_diff_sign_of_eq`, `decoderP_eq_of_usable`, `salt_step_ne`,
  `ewalk_first_present`, `opening_eq_of_salt_line`, `emitted_pack_eq`,
  `lastWriter_channel` and `lastWriter_grid` given writer evidence.
  Branch `bramcohen/w9-reader-ready` `0a3671a1f` and `bramcohen/w2-reader-local` `1014d882c`
  have SignLogReaderCap2752 `successful`, `extract` for the ideal loop,
  `Success.localSupply`, `Trace.latest`, `Trace.writers`,
  `Writers.atIndex`, `inputs_eq`, `wire`, `gridLastWriter`.
  **Premise.** Extract actual successful visits, replay facts (active,
  off, salt line, background and support), retained selector and coverage.
  Reconcile the latter grid's Tp (Q−4) with N = Q−6, checking the tape
  and selector after any reindexing.
* **§2.3, fields.** Main SignHeadTransfer has `OwnerInputs.triple`,
  `PackValue.addr`, `PackValue.triple`, SignOwnerEmitted has `emit`,
  `emit_from_memory`, SignEmittedVerifier2752 has `Emitted.typed`,
  `round_trip`. **Premise.** Construct S11's full last writer for the
  returned issue and encoded payload. Cover salt and guard 0–1, mates
  2–3, deep 4–47, cuts 48–133, nonce and quotient 134–143, paths
  144–179. Preserve offsets 0, 8, 16 at 0x70000 + 24i through later
  stores. The path cursor goes from 0x710e0 to 0x70d80. See field paper
  `c5796a27a` and partial control work `d6c838105`.
* **§3.1–3.2.** R9 branch ReaderStepsOff2752 (`3a26ed29d`) gives
  `first_read_of_history`, `replayCore_grow_of_suffix`,
  `mem_terminal_of_suffix`, `rule_at_gate`, `localStep_deep`,
  `localStep_deep_unary`, `localStep_deep_pair`, `localStep_quarter`,
  `localStep_middle`, `localStep_upper_chain`, `localStep_upper_fixed`,
  `stepsAt_of_gate_trace`, `stepsOff_gate`, `stepsOff_grid`.
  **Premise.** Construct GateDescentTrace (hAt, start, unaryQuery,
  pairQuery) for accepted verification. Recover the three public-key
  stages, joins at four layers, two-stage tips including the wide last
  slot, WOTS cuts, judge and HT0 owner grants. Show prescribed successors
  and granted operands at actual first reads. Transfer to the terminal
  gathered set before quantifying over arbitrary trial histories.
* **§3.3.** Main Uniform2754TransportBottomDriverTarget `pin_alias`
  needs examined and saved equalities. Uniform2752DescentCover has
  `guard_of_mem`, ReaderSignal2752 has `signal_of_parts`, `descentK_actual`.
  R9 branch ReaderBytes2752 (`237857586`) gives `pathQuotient_recover`,
  `leafQuotient_recover`, `topQuotient_recover`, `pick_of_top_operand`,
  `sig_eq_of_fields`, `bind_accepted`, `bytes_not_signed`.
  ReaderIssueLog2752 gives `verify2752_reads_msg`,
  `issueLog_signal_of_history`, `signal_of_kept_pad_2752`,
  `signal_of_kept_priced_2752`. **Premise.** Supply BoundTo for the
  *same* earlier signed opening (salt_eq, guard_eq, marks_eq, lastTip_eq,
  leafNonce_eq, ringNonce_eq, top_op, leaf_op, path_op) from reverse
  descent and writer agreement. In the unsigned case use the observed
  message frame. Decoding alone cannot choose that opening.

## R9 §§4–5 — marker and population hypotheses

Main has ReaderMiddleGate2752 `hit_live` and the following
Uniform2752ReaderPopulation results. The R9 branch adds ReaderResidual2752
(`0a92b18fe`).

| Input | Main | R9 branch | Physical premise |
| --- | --- | --- | --- |
| Kc | Slots `slot_count`, `slot_total`, Grid `grid_slots` | `ind_hitMid_le_middleCount`, `kc_unusable_le`, `kc_usable_le`, `hKb_of_markers` | Prove projected Pp stability through all earlier commands, including failed signs and changes of prescription. No read of the deleted genuine tuple before launch. Construct inSign and the injective padSlot / midSlot transfers even on usable copies without Keep. Use 26 ordinals in general, 15 only for the cap. |
| I | Risk `issue_total`, Grid `grid_risk` | `hI_of_vp_fibers` | Construct splitP after deletion on destination copies, including unusable copies. Prove the good-map exception ≤ 2⁻¹⁵⁰⁰ and inactive repeat ≤ 119808 f with the unconditioned owner/deep marginal. Bound off-diagonal equalities allowing both line orders. Handle equal halves via earlier quarter equality. |
| L | Tape `trade`, `first_read`, `finite_target`, Pair `ReadAfter.bound`, `single_word`, `paired`, `tape_links`, Links `link_rate`, `link_group`, Risk `linked_total`, Grid `grid_links` | `linked_scalar_bound`, `sum_ind_splitAt`, `tape_linked_sum`, `hL_of_tapes` | Realize the four stage-inversion cases, target sizes and unique first read of the fixed successor. Resample the suffix and redo exchange in pre-exchange coordinates for 6Nf². |

Main ReaderGrid2752 `coupled_grid`, `signSplitKG_mono`, `cnt_four`,
ReaderGridP2752 `coupled_gridP` and Uniform2752ReaderPopulationPath
`installed_population` give the conditional assembly. Branch `bramcohen/w2-r9-grid`
`297b9de89` has `installedPath2752_gates_pop` and
`installedPath2752_place_pop`. See also `residual_pop` on the R9 branch
and `installedPath2752_place_assembled_pop`, `hI_pop_of_dest_fibers`,
`hL_pop_of_preExchange` at `a7c8eb128`. Choose one wrapper where names
overlap. The two partitions count the same copies with their multiplicities.
Fixing an exterior first fixes the tape and loses the linked estimate.

## Follow-up on the three exposed interfaces

The following statement targets and paper proofs are available for audit.
The links pin the notes independently of their landing order. The Lean
premises above remain open until the proofs and physical instances land.

* [R7 indexed packets](https://github.com/bramcohen/shrincsplus-ring-golf/blob/465b5e3145203b5f4ab8c3bd04f39460813803be/docs/reduction/ReaderIndexedPackets2752.md)
  uses occurrence in the full trace before applying each reply equation.
  The same induction proves equality on the placed table and after edits
  preserving just the requested PRF and true packet words. The image still
  has to realize the ideal leaf evaluation.
* [R9 upper recovery](https://github.com/bramcohen/shrincsplus-ring-golf/blob/48291300bde25f03eaf0daf874ffb1da402b9628/docs/reduction/ReaderUpperRecovery2752.md)
  uses strict column order for reverse coverage. Apply the recorded owner
  draw rule at HT0, where upperOffer fails. StartAt needs the accepted
  read trace, selection, R1, R7 and the release rules. For BoundTo retain
  lower operand equalities, the signed witness and S11. Event.Mem by itself
  supplies no field equality.
* [R9 projected markers](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b32e265ea4f2ab5ac131c847203cc876e47c609b/docs/reduction/ReaderProjectedMarkers2752.md)
  separates real replay from service replay through the padding block,
  constructs both injections and splits the full destination population.
  It derives both finite map tails and the 119808 f union bound. Remaining
  physical inputs include the common installed measure, pre-launch read
  separation, earlier active writer agreement and the owner activity test.
