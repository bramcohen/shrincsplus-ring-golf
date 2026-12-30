# Closing security at 2,752 bytes

Snapshot `137de36078`. The finish line is a declaration with type
`Alias29.U2752.images2752.Security` in an ordinary Lean import, with
no assumptions on the reader, the machine, or numerical comparisons.
The [ledger](Ledger2752.md) stops one implication earlier. Its reader
uses completeness to delete honest failures. Leaving that premise on
the final theorem would miss this milestone. Resource gates are separate.

Use [Narrow.security_images2752_rankStep](../../src/Uniform2752FinalPProductRootCostV5N.lean)
with R, hM1, hH1 and hkg. Import
[rankStepHoldsNarrow_fact](../../src/Uniform2752FinalPProductRankSlicesAll.lean)
for the instance. This route uses joint retain, the 75 pair total and
the unrestricted large-load comparison. It needs neither a new D1
certificate nor a revised chain estimate.

## Reading the work list

The first column identifies a deliverable. Dependencies refer to those
identifiers. **Main** means the statement or field is on main. It may
still need an instance. **Port** means a proposed Lean interface.
**Local** marks an interface awaiting build and integration.
**Missing** introduces a suggested local name and
file here. A field name on main identifies the exact type to inhabit,
including all its binders. Files below are relative to `src/` unless
linked to a note. Owner labels identify the assigned proof role.
**S** is under about 200 lines, **M** 200–1000, **L** over 1000 or a
generated table. These
estimates cover the work in each row after its dependencies.

For a direct cross-check, read the 27 paper or missing entries of
the ledger in their table order. They map to the following IDs.

| Ledger group | IDs in ledger order |
|---|---|
| Key prefix and reader | G, R, R4, R1, R2, R3, R5, R6, R8 with R11, R7, R9, R10 |
| Heavy bill | H0, H1, H2, H3, H4 |
| Low bill and retain | M, Z, W3, W1 with W2, W, W4 |
| Interior and late | J1, J2, J3, L |

## Honest input and call floors

[ReaderTop §1](ReaderTop2752.md) needs a bound on the joint test of
**all** messages for each secret. Apply
[completeness_of_lost_key_run](../../src/Uniform2754CompletenessLostKeyRun.lean)
directly. Its inputs are keygen totality, agreement on successful
outputs, the lost event and its probability bound, the joint tail
outside that event and the sum budget. This is the direct case of
[honest_of_limits](../../src/Assembly2752Limits.lean) with only the
premises needed for completeness. Taking the first projection after
constructing all three evidence records would still require their
other fields.

Field numbers follow [TopInputs](TopInputs2752.md). The security
route uses **K1–K4, S1–S2, S8–S12, A2–A4 and the direct inputs of A5**.
The cost and termination fields have separate consumers in the full
certificate.

| ID | Target and status | Owner | Size | Dependencies and discharge |
|---|---|---|---|---|
| K | Main [Keygen.total_and_terminates](../../src/Keygen2752.lean), first projection | keygen scan | L | K1–K4. Supply a plan, common budget, cycle fit and local paths. With [path_of_tie_at](../../src/Top2752KeygenEvidence.lean) supply leaves, first, picked and retry, equality of budgets and the step inequality for each secret. |
| S | Main [Issued.verify_sign](../../src/IssuedSignatures.lean) | signing evidence | L | S1–S2 and S8–S12. Give fuel, slots, wire, query, accepts, issue and verify. Use [limits_proved](../../src/VerifierLimits2752.lean) for verification cycles. A counter in memory may support the signing invariant. |
| A | Direct lost-key and joint tail bounds | security assembly | L | K, S. A2–A4 and direct A5. Choose lost, eK, eT. Bound lost for every key and joint non-lost signing failure for every key and message on the same oracle. Require eK + 2²⁵⁶ eT ≤ FAILURE. |
| C | Local `images2752_complete` in `SecurityClose2752.lean` | security assembly | S | K, S, A. Use the direct theorem above on the fixed images. No AverageSign model or compression moment enters this proof. |
| G | Port [KeygenFloor.keygen_prefix and hkg](KeygenPrefixPort2752.md) | key prefix | L | Count the loader, both chain HASH sites, PRF groups and first parent. Give [hkg_of_prefix](../../src/Uniform2752KeygenFloor.lean) a PrefixCalls witness for 380724 calls within fuel for every hash and secret. |
| F | Port [successful sign call floor](Uniform2754WorkerThreeSignCallFloor2752.md) | floor analysis, then signing floor Lean | L | [ReaderPath §2](ReaderPath2752.md). Each counted successful sign contributes at least 3217187 raw calls, repeats included. Obtain this on the retained execution. |

## Reader

All field references in this table are to [Reader2752 and RowsPremise](../../src/Uniform2752SecurityImages2752.lean)
unless linked elsewhere. Work at the same adversary a and Q with
380724 ≤ Q and Q−2 ≤ 2¹²⁷. Fix the physical representation before
proving the component identities. In particular the projections to
service and the installed experiment must come from the same draw.

| ID | Ledger row and exact target | Owner | Size | Dependencies and discharge |
|---|---|---|---|---|
| R1 | Main Dm, hDm, Ut, Us, Ub, Uo | reader rows | L | Enlarge [runDomain2752](../../src/Uniform2752RunDomain.lean) before sampling. Build [UpperRow](../../src/Uniform2752MaskUpperWitness.lean) and [OwnerRow](../../src/Uniform2752MaskOwnerWitness.lean) on all arguments, with disabled tags and isolated owner exits. |
| R2 | Main ft, fs, fb, fo except issue, [UpperFacts and OwnerFacts](../../src/Uniform2752MaskFirstFacts.lean) | reader rows | L | R1. Supply sp, short, pairs, carry and loss at layers 3,2,1,0. Construct the distinct list from the nondraw part, with a uniform bound at every old argument. |
| R3 | Main UpperFacts.issue at three layers and OwnerFacts.issue | reader rows | L | R2. [ReaderFirstPass](ReaderFirstPass2752.md) needs the loaded execution through the first stop for each replacement. Exclude every completed upper zero witness and prove a finite owner exit even on unvisited blocks. |
| R4 | Port `Uniform2752.Reader.Prep` | reader rows | L | R1. [Common preparation](ReaderPreparation2752.md) for cmp and top. Fix the player tape, triangular draws, lifts, selector and tag law. Prove key cancellation at positive mass. Use defaults off support. |
| R5 | Main rows, proposed `rowsPremise_any` | reader rows | S | R1. Take both record types to be the whole input, record and keep to be identity and joint to be the diagonal image of avgKeys nu (original Dm). Read all four decisions from that input. Projection gives joint_fst and the diagonal gives rec_keep. The physical coupling still belongs to R6–R8. |
| R6 | Main Msg, C, coin, v, adv, amount, cmp and [Comparison.main, rare, other](../../src/Uniform2752FinalPAveraged.lean) | reader rows | L | R3, R4. Build the [service](ReaderService2752.md), timed policy, both decoders and terminal replay for all permitted lifetimes and prices. Fix n and gap to zero and the amount to the supported lifetime mean with the stated defaults. |
| R7 | Main [coupled_full4](../../src/Uniform2752CoupledUpper.lean), missing physical instance `coupledFour2752` in `ReaderGate2752.lean` | player path | L | R6. Physical gate and clock in [ReaderMixture §4](ReaderMixture2752.md). Include upper chain, tree, judge and key cells as the fourth family. Match suffix i to reader 4+i. Check placement, disjointness and unavailable live inputs. |
| R8 | Missing `installedWin2752` in `ReaderTop2752.lean`, deletion and two marginals | player path | L | C, R4, R7. Prove [ReaderTop (1)](ReaderTop2752.md) via [idealEqTrial and transferAtKey](../../src/Uniform2752MachineTransfer.lean) and the exchange. Retain secret, coins and honest test jointly. Keep the source amount marginal. |
| R9 | Main [SignSplitKG](../../src/Uniform2752PlayerGuards.lean), [DescentK](../../src/Uniform2752PlayerPathKeepG.lean) and [residual_sum](../../src/Uniform2752PlayerResidual.lean) inputs | player path | L | G, F, R7. Supply common exteriors, synchronized sign and verifier logs, grants, earliest inactive issue, prefix closure and terminal guards. Prove hI, hK and hL under the full draw. [ReaderGuards](ReaderGuards2752.md) gives the specialization. |
| R10 | Missing `installedPath2752` in `ReaderPath2752.lean` for [ReaderPath (1)](ReaderPath2752.md) | player path | L | R9. Instantiate [reader_pay, usable_split and reader_final](../../src/Uniform2752ReaderGuards.lean). Pay live hits on the original tape, count uncached forms once, extend by zero and include unusable mass. With N = Q−6 and f = 2⁻¹²⁸ the extra residual is launchDelta ε + 6Nf². |
| R11 | Main top | player path | M | R8, R10. Absorb deletion and residual with the four initial fees. Prove win a Q ≤ ofReal biasFactor times the key expectation of the exact R6 amount. |
| R | Main R of security_images2752_rankStep, missing constructor `reader2752` in `ReaderAssembly2752.lean` | reader rows | S | R1, R3, R5, R6, R11. Assemble [one Reader2752](ReaderAssembly2752.md) for each admissible a,Q. |

## Heavy bill

Use [LargePort](LargePort2752.md) for all six comparisons on the
same Prices value. The proposed declarations have no closed supplier
on this snapshot. Size includes proving the corresponding physical
inequality, numerical majorant and summation.

| ID | Ledger row and exact target | Owner | Size | Dependencies and discharge |
|---|---|---|---|---|
| H0 | Port LargePort.rp, keepAll and the hR, A, B₁–B₄, h₁–h₄, cover arguments of [hH1_of_inputs](../../src/Uniform2752HeavyBillParts.lean) | heavy bill | S | Set Rp to the actual regular probability, keepAll true, four empty sets. Match live i to q=i+1. |
| H1 | Port LargePort.h16, h32, h64 | heavy bill | L | H0. Physical.sweep and Arithmetic.sweep, sw16, sw32, sw64 for 78 regular rows at loads 46 and above. Caps 1199707, 4037459 and 47150 ticks. |
| H2 | Port LargePort.rest and hm | heavy bill | L | H0. Physical.first, mid and Arithmetic.first, mid, firstSum, midSum, spillSum. Split (32,29) in both sums. Use 388974387 and 9256927 + 21242 ticks. Keep the outer 303597 allowance separate. |
| H3 | Port LargePort.hf | heavy bill | L | H0. Physical.finalDate and Arithmetic.finalSum. Use [HighTerminal §5](Uniform2754WorkerThreeHighTerminal2752.md) at 408 triples. Set lastTicks k n j b to the row ceiling at b.val = 0 and zero elsewhere. Sum 108970753 ticks, leaving 5991183 below 114961936. Prove the physical and prefix comparisons for the whole date before summing. |
| H4 | Alternative count test, missing `cappedRest` and `cappedMiddle` in `LargeCapped2752.lean` | unowned | L | Optional replacement for H2 and the keepAll choice. Use [SplitAudit §4](Uniform2754WorkerThreeSplitAudit2752.md) with Helpers.A throughout. Remove the explicit spill before rounding. Prove rest ≤ 390189042 and hm ≤ 9286386 on A. |
| H | Port LargePort.heavy | heavy bill | S | H1, H2, H3. Instantiate the two proof structures for one table to give hH1, namely 10⁶ · largeBill coreHeavy ≤ 71358/100. |

## Retain, joint interior and late bill

The 26 direct bounds and 69 width bounds are the open numerical
inputs on this route. [check_grid and ready_grid](../../src/Uniform2752WalkGuardGrid.lean)
are unconditional in cuts and t. Use them at the 27 late setups to
give Check and ready directly to the flight argument. They bypass
the 162 stage pairs. They do not prove the stronger gross inequalities
of [RetainSource.Evidence](RetainSource2752.md).

| ID | Ledger row and exact target | Owner | Size | Dependencies and discharge |
|---|---|---|---|---|
| Z | Port [grouped bound](RetainGrouped2752.md) and [integer contraction](RetainGrid2752.md) | grouped comparison and retain port | L | Prove zRow(q−1) ≤ B(q) from the actual books for q=3…28. Bound the rounded operands, verify the four bit limits and extract the 26 ceilings in millionths. The replay gives 1029945644 millionths in total, conditional on the operand bounds. Replace the old 2⁷¹ caps in [JointRows and directOfRows](RetainJointPort2752.md). |
| W1 | Walk numerical inputs, port [Receipt.paid, room and Receipt.sound](WalkPort2752.md) | width bills | L | Supply 69 receipts on the fixed grid, three per load 6…28. Bound eight positions per receipt after summing d. Alternatively prove bill ≤ U and apply [receipt](RetainSource2752.md). |
| W2 | Walk stage inputs, main Reuse.check_grid and ready_grid | grid proof, done | S | Specialize both results to the same cuts as W1. No saved stream or external state equality is needed on this route. |
| W3 | Natural terminal, port [WalkRows and terminalOfRows](RetainJointPort2752.md) and [walk6 through walk28](WalkPort2752.md) | retain port | M | W1, W2. Through 19 use joined_eq_sum. From 20 use joined_large, flightUpper and entire. Use the existing three small measured bounds. Sum ≤ 105096406426/10⁹. |
| W4 | Retain replay identification, missing `sourceRows2752` in `RetainJoint2752.lean` | retain port | S | Z, W3. Pair the revised JointRows and the original WalkRows on the actual source. This is the ledger's open identification. It adds no further numeric check once both proofs use the specified functions. |
| W | Source comparisons to retain, port [retainOfRows](RetainJointPort2752.md) | retain port | S | W4. Use 1029.945644 + 105.096406426 = 1135.042050426 ≤ 1136. Apply retain_natural for ∑ retainedAt ≤ 1136 + 123/1000. Restate the port with the revised caps before applying it. |
| J1 | Joint plan, positivity and dom, main [PathsAt](../../src/Uniform2752InteriorBandSchedule.lean), port [Covers](BandPort2752.md) | band port | L | Construct the finite paths with valid keys and nonnegative masses. Prove the pointwise cover on interiorD ∧ Helpers.A for the selected plan using [BandCover](BandCover2752.md). |
| J2 | Physical Sound, main [BandProof and sound_of_programs](../../src/Uniform2752InteriorBandProgramSound.lean), port DrawPaid and paidSound | band port | L | J1. Instantiate the physical program per selected case, prove recurrence and exact evaluation at previous. Pay the entire trace fibre once at the unconditional price. Bound ordinary f by affine Y, keeping all zero cases. |
| J3 | 75 width/load bounds, port [onePair, PairBound, PairTotal and jointPairs](BandPort2752.md) | band port | L | J2. Prove each sumBound for that f. Use the exact weights, one ceiling per pair and 2220768243 + 3752528 ticks. Produce 2²⁰ · totalCost exactRows ≤ 2224520771. |
| L | Late low loads, port [lowTicks2752, lo2752, lateDirect2752, lateBatched2752 and lateSum2752](LatePort2752.md) | late bill | L | Discharge the 12 q=3…6 comparisons for [Six.weighted](../../src/LateDirectChecked.lean). Instantiate the shared projection and weightedIncompleteClosed, then the batched cap. Check availability of the generated shared rows on the build branch. |
| M | F, J, L and hF, hJ, hL, main [hM1_of_fold](../../src/Uniform2752LocalFourHM1Fold.lean) | security assembly | S | W, J3, L. Use the generic `images2752_low_bill` in `SecurityClose2752.lean` with the scale 5713/4002 and F=1136, J=2224520771/2²⁰, L=1144. Check F ≤ 1432 and J ≤ 2135.5. Prove 10⁶ · (5713/4002) · tableCost repairRate ≤ 10375. |
| X | Local `images2752_security` in `SecurityClose2752.lean` | security assembly | S | R, M, H, G and the rank instance. Apply security_images2752_rankStep with no free arguments left. |

## Named inputs and where they close

This index follows the application above down to the interfaces
that still need witnesses. Main means a declaration exists. It
does not turn a named assumption into a proved fact.

| Input on the selected route | Discharging row |
|---|---|
| Keygen.Plan, Budget, fits, Local | K. The keygen output must exist even on fallback. |
| fuel, slots, wire, query, accepts, issue, verify | S. The same parameters must serve Issued.Signing and Issued.Verify. The wire can use full buffers as both types with stamp t b = t, salt and pack identity and parse = some. Defining accepts by the verifier path makes S12 immediate by parse injectivity. S11 must then establish that very path for each issued buffer and reach the correct query. |
| [Plan.lost_bound](../../src/Uniform2752TopKey.lean) inputs D, covers, draws and onMiss | A, coordinated with K. Use the event that the tree returns none. This probability bound needs a cover of its own even when dropping K5–K7. |
| [JointSeamAvg.tail_all](../../src/Uniform2752JointSeamAvg.lean) and [key_direct](../../src/Uniform2752KeyFailure.lean) | A, coordinated with S. Supply Family for the same lost event, including CandidateImage, Loaded and FreshVisitAvg at each secret and message. With eK = 717/2¹⁴² and eT = 2⁻³⁹⁵ the sum is 725/2¹⁴². Use frames_only_budget after key_direct. |
| PrefixCalls and the prefix argument of hkg_of_prefix | G. [CSeg](KeygenPrefixPort2752.md) is proposed. Preserve calls in exact simulation cuts. |
| Reader2752, its Fintype and DecidableEq fields, RowsPremise, Comparison | R assembles R1–R6 and R11. R5 supplies record, bt, bs, bb, bo, rec_top, rec_suffix, rec_branch, rec_owner, B, keep, joint and its two laws. R6 supplies all finite instances. |
| UpperRow.enabled_hi, e_hi and OwnerRow.t_hi, nb_F | R1 for each secret and raw table, including off support. |
| [DrawSplit, FirstPass, FirstPasses](../../src/Uniform2752MaskRows.lean), UpperFacts, OwnerFacts | R2, R3 via firstPasses_of_facts and law_of_facts. |
| [Schema, FreeNone, RuleOff](../../src/Uniform2752CoupledSchema.lean), [Uses, OffN](../../src/Uniform2752CoupledService.lean), [Adaptive](../../src/Uniform2752CoupledExchange.lean) | R7 instantiates the schema and schedule. R8 uses sum_transfer on the actual free coordinates. |
| [Deep, OtherDisj, OtherFree, OtherOff, Prescribed, BgForm](../../src/Uniform2752CoupledDeepRule.lean) | R7. Use the placed representative at the actual label. The snapshot's [prescribed_canon](../../src/Uniform2752CoupledTables.lean) asks for equality at every label. Prove Prescribed directly or narrow that premise. |
| Family.free_law, presc_law, dec_enc, GateDisj, TableWord, Background and the equality of the other rule | R7 on every history. Use the four-family instance for upper hits. See [coupled_gate](../../src/Uniform2752CoupledGate.lean). |
| [UData, PhysLive, UpShape, gate_disj4 and tableword4](../../src/Uniform2752CoupledUpper.lean) | R7. For every chain query at the physical packet, the submitted live operand equals its actual label. Verify Shape on all upper cells, including free ones. Extend W by table lookup on unused arguments and prove CandWord. |
| [covered_of_steps](../../src/Uniform2752DescentRows.lean) arguments hAt, mateStep, actStep, pairStep and start | R9. Use both ordered root outputs, unary and pair steps at each first occurrence and the final active cut 13+c. Instantiate event_of_covered at the actual gathered list. |
| Main [StepsOff and descentK_of_steps](../../src/Uniform2752DescentAssembly.lean) | R9. Physical steps off the paid events belong to the synchronized descent. Supply Steps for the actual list and use [mem_prefix](../../src/Uniform2752DescentPrefix.lean) for its prefix. |
| QData, MData, RData, VarSel, FixedIn, ValOut, UniqueM, CandWord, RecShape and the installation assumptions | R7 via [ReaderMixture §4](ReaderMixture2752.md). Match candidates to actual words. Pair seeds and show equality off installed addresses for [bg_reduce](../../src/Uniform2752CoupledInstall.lean). |
| [Coupled](../../src/Uniform2752PlayerPathCases.lean), AllSites, AvailSpec, Close, Required, ProjEq and the three terminal memberships of [covered_of_mem](../../src/Uniform2752DescentCover.lean) | R7 for the table, R9 for first occurrences, hidden inputs, closure growth, no marks and the actual submitted bits through degree 35. |
| pay_cases_keep_gk arguments w0, w1, Keep, InputEvent, coupled, split, descent and the event data | R9. Use weight one, retained wins, SignSplitKG with no IGen and DescentK. Use the actual list in the physical descent and event_nil on the auxiliary list. |
| residual_sum arguments I, L, Kc, star, mid, ε, N, hI, hK, hL | R9 supplies the three estimates. R10 combines them with the policy price. Keep Kc on the full draw. |
| Rp, hR, h16, h32, h64, A, B₁–B₄, h₁–h₄, cover, rest, hm, hf | H0–H3. LargePort.Prices, Physical and Arithmetic are proposed in [LargePort](LargePort2752.md). H4 is a different common choice of A. |
| Sheet, scale, retain, joint, late, hF, hJ, hL | M with sheet ⟨5713/4002,0,0,0,0⟩. W, J3 and L supply the amounts. |
| retain_natural unit positivity, direct and terminal. JointRows, WalkRows, Receipt, Check, ready | Z, W1–W4. Only Check and ready are needed from the proposed StreamInput, AtStage and guard route. W2 gives both directly. |
| PathsAt.pos, valid, PathKey.Valid, cover, Sound, BandProof.checks, recur, eval, pay | J1 for the schedule and cover. J2 for [Inputs, Program.Checked](../../src/Uniform2752InteriorBandProgram.lean), RecurTarget, the successful evaluation and whole-fibre price. |
| [Ends, MixRows, Initial, Terminal](../../src/Uniform2752InteriorBandEnds.lean), [EntryFit, MixFit](../../src/Uniform2752InteriorBandEntryFit.lean), PhysicalDate, w0, init0, terminal, legal, mass, entry | J2 via [physical_program](../../src/Uniform2752InteriorBandPhysicalProgram.lean). These supply the checked row, support and entry inequalities. |
| Covers, DrawPaid, PairBound, PairTotal in [BandPort](BandPort2752.md) | J1, J2, J3. Certified against xOf is needed only on the individual fallback. |
| Six.weighted low input and [weightedLate](../../src/Uniform2754ChainLateProofDpWeightedClose.lean) inputs | L. Use the late direct proof and [weightedIncompleteClosed](../../src/Uniform2754ChainLateProofDpIncompleteClosed.lean). |
| RankStepHoldsNarrow, hT, R, hM1, hH1, hkg | X. The rank instance and rootCostV_chosen already supply the first two. The others are R, M, H and G. |

[Request Physical](../../src/Uniform2752ReqCallsPackets.lean)
is a separate structure with nonneg, stable, base, request, work
and loss fields. If used for the signing failure estimate, supply
it under A. It cannot discharge LargePort.Physical.

## Additional obligations for the full certificate

* K5–K7 follow on the shared [KeygenTie](../../src/Top2752KeygenEvidence.lean)
  route using the footprint and [Local.budget_iff](../../src/KeygenTreeMoment.lean)
  applied to keygen_moment_of_tie. No uniform 395260 cap is needed.
* S3–S7 supply signing termination. Choosing fuel and slots equal to
  one still constrains S11. Using a false ready predicate in
  [SignLoop.Checked](../../src/SignLoopTermination.lean) makes Local
  vacuous but requires the entry segment to cover the whole run
  within its prices. It does not provide the Issued.Signing path.
* A1 supplies the signing moment. In [AverageSign](../../src/SignAverageMoment.lean)
  take the union of the message footprints as queries and the exact
  compression count as count. This supplies queries, covers, count
  and dominates. The moment remains to prove. The split route also
  needs a joint cover and the early failure estimate.

## Separate routes

* **D1, assigned to the direct bound role.** [Certificates](../../src/Uniform2754IncompleteD1AreaSchedule2752.lean)
  needs dom, book and input. [bank](../../src/Uniform2754IncompleteD1Schedule2752.lean)
  supplies Bank and [capped](../../src/Uniform2754IncompleteD1Targets2752.lean)
  bounds the target sum. A separate L task must still supply hasPrices,
  the moment comparison, and 2016 CellCheckHatAt instances with Fits,
  packed Inputs, area and fits, MarkerWords and the capDot inequalities.
  [Quote and Bounds](../../src/Uniform2754IncompleteD1MarkerPair2752.lean)
  can supply marker comparisons. [Rerouting](D1Routes2752.md) preserves
  the comparisons but supplies no packed fit. This is the gapRows
  route, separate from the late pooled incomplete sum in L.
* **Revised chain, assigned to the revised chain role.** The L task for
  [byRBooks](../../src/Uniform2754ChainThreeNamedRevisedBins.lean)
  needs RBooks including RPool.ok, and the per-load rExcess bound.
  It prices tripleRows. J3 instead prices all of exactRows together.

## Critical path and unowned work

Counting dependencies in this decomposition, the longest chain is
**R1 → R2 → R3 → R6 → R7 → R9 → R10 → R11 → R → X**.
R4 feeds R6 directly. R5 only feeds R. R8 joins
at R11 and needs C. Start K and S early enough to feed A and C.
The ordering measures dependency depth. Durations remain unknown.
Z still needs the source comparison and certified arithmetic on the parallel path
Z → W4 → W → M → X.

All mandatory rows have assigned owners. The security assembly
role takes A after K and S specify their outputs. **Unowned
optional work** is H4. Taking H0–H3 avoids H4.
