# Security ledger at 2,752 bytes

Snapshot `fa852b5c3f`. The target here is the last argument of
[images2752_certificate_of](../../src/Assembly2752Limits.lean),
`images2752.Completeness → images2752.Security`. Introduce Completeness
before building the reader. The outer theorem uses KeyEvidence,
SignEvidence and AverageEvidence to supply the honest side. Those
are separate from this implication. See [TopInputs](TopInputs2752.md)
for their interfaces.

Use **F = 1023.28**, **J = 2224525675 / 2²⁰**, **L = 1144** in µG.
The joint number includes spill. A tick is 2⁻²⁰ µG. This gives
422.74699756622314453125 µG of room in the balance. The 0.123
retained fee is outside F. The same three choices fit either cap
theorem. The Bands theorem also permits the original tick table.

Read the status of each row locally. **a** means a Lean proof in the
source on main, with the hypotheses shown or traced below. **b** means
a paper result reviewed as holding at the stated scope. **c** means
a paper supplier without a confirmed independent review here.
**d** means an input for which the cited work still leaves the indicated
identification missing. A reviewed implication does not upgrade its
premises. Numerical replay checks the stated calculation. No combined
build, availability of excluded tables or competition resource result
is asserted.

| Consumer or input | Status | Supplier and scope |
|---|:---:|---|
| Security from the common inputs | a | [security_inputs_bands](../../src/Uniform2752SecurityInputsBands.lean) or [security_inputs_fold](../../src/Uniform2752SecurityInputsFold.lean) calls [Narrow.security_images2752_rankStep](../../src/Uniform2752FinalPProductRootCostV5N.lean) with the rank instance, R, hM1, hH1 and hkg. `rootCostV_chosen` supplies the chosen cells to [security_images2752_rootCostV](../../src/Uniform2752SecurityImagesRootCost.lean). |
| Rank instance | a | Import [rankStepHoldsNarrow_fact](../../src/Uniform2752FinalPProductRankSlicesAll.lean), from `RankCert.fullSlicesHold` on 21 slices. Use the instance independently of the allocation in that file. |
| Budget split | a | [security_images2752](../../src/Uniform2752SecurityImages2752.lean) and [security_of_leaf](../../src/Uniform2752Leaf221Glue.lean) use the keygen floor below 380724 and probability at most one above Q−2 = 2¹²⁷. R is needed for every adversary with 380724 ≤ Q and Q−2 ≤ 2¹²⁷. |
| hkg, every hash and secret | b | [KeygenCallFloor §§2–4](KeygenCallFloor2752.md) counts 447 + 412·923 + 1 raw calls including the first parent, within fuel. [hkg_of_prefix](../../src/Uniform2752KeygenFloor.lean) consumes the prefix. Its `keygen_compressions` alone counts blocks. |
| R, one reader at each such a,Q | b | [ReaderAssembly §§2–4](ReaderAssembly2752.md) gives the conditional construction of [Reader2752](../../src/Uniform2752SecurityImages2752.lean). Use the same rows, law and amount in cmp and top. Both n and gap are zero. |
| Common preparation for rows, cmp and top | c | [ReaderPreparation §§1–5](ReaderPreparation2752.md) fixes the player coins, selector and finite tag law before choosing a quote. Verify the joint construction with the path estimate below. |
| Dm, hDm, Ut, Us, Ub, Uo | b | [ReaderAssembly §2](ReaderAssembly2752.md) enlarges [runDomain2752](../../src/Uniform2752RunDomain.lean) before sampling. Use distinguished source coordinates, physical placement at destination, disabled tags outside zeros and isolated normalized owner exits. |
| ft, fs, fb, fo, list and loss | c | [LocalRows §§1–5](Uniform2754WorkerThreeLocalRows.md) supplies the split, carry, distinct list and short probability separately at layers 3, 2, 1, 0. The bound is for uniform replacement of the whole block at every old argument. |
| Four issue implications | b | [ReaderFirstPass §§2–6](ReaderFirstPass2752.md) on the loaded signer, conditional on the local packet, list and menu statements. Upper issue excludes each completed zero witness. Owner issue needs a finite accepting exit even on unvisited blocks. [law_of_facts](../../src/Uniform2752MaskFirstFacts.lean) combines the facts. |
| rows, including joint_fst and rec_keep | b | [ReaderAssembly §3](ReaderAssembly2752.md) uses the four decision functions as record on all keys. [ReaderMixture §§2–3](ReaderMixture2752.md) gives the uniform source by triangular placement, cylinder completion, lifts and owner permutation. Use the exposed record only on support. |
| Msg, C, coin, v, adv, amount, cmp | b | [ReaderComparison](ReaderComparison2752.md) and [ReaderService §§1–5](ReaderService2752.md) use conditional tags, fair Q−2 words, safe timed policy, the strong or rare decoder and terminal replay. The amount is the lifetime 2⁴⁰ mean on supported usable keys, zero on other usable keys and one on unusable keys. This handles all prices and permitted lifetimes of [Comparison](../../src/Uniform2752FinalPAveraged.lean). |
| top, deletion and two marginals | b | [ReaderTop §§1–2,5](ReaderTop2752.md) uses Completeness and [idealEqTrial, transferAtKey](../../src/Uniform2752MachineTransfer.lean). [ReaderMixture §§3–5](ReaderMixture2752.md) cancels the source key mass before exchanging free words. Keep the installed marginal jointly with the secret, coins and honest test. |
| First-read agreement | a | [coupled_gate](../../src/Uniform2752CoupledGate.lean) requires the same other rule, GateDisj, Prescribed, BgForm, TableWord and Background. [request_gen, seed_gen, images_off, bg_reduce](../../src/Uniform2752CoupledInstall.lean) give the installation reductions with seed pairing and off-install equality. |
| Physical gate and clock | b | [ReaderMixture §4](ReaderMixture2752.md) and [ReaderService §3](ReaderService2752.md) use quarter, middle, recorded and upper families in N1, gateAt and OtherEvent at suffix i and reader 4+i. Unavailable upper inputs force a skip. Equality of the live operand alone gives the hit. The three-family specialization omits this case. |
| Sign, descent and residual interfaces | a | [close_restrict, pay_cases_keep_gk](../../src/Uniform2752PlayerGuards.lean) use the guarded split. [ind_residual, residual_sum](../../src/Uniform2752PlayerResidual.lean) combine inactive and linked bounds given the component inequalities. |
| Physical inputs for those interfaces | b | [PlayerInputs](PlayerInputs2752.md), [PlayerGuards](PlayerGuards2752.md) and [PlayerResidual](PlayerResidual2752.md) give conditional grants, guarded earliest inactive issue, hidden tests and linked exceptions. Keep the no-earlier-hit conditions through the sign. |
| top, path and price estimate on that draw | c | [ReaderPath §§2–5](ReaderPath2752.md) including [PlayerDescent](PlayerDescent2752.md) supplies the joint path argument. It needs the signer call floor, common service and verification history, live fees and conditional repeat bounds. For N = Q−6, f = 2⁻¹²⁸ and unusable mass ε ≤ 2⁻¹⁶⁰, its extra debit is 2⁻¹⁵⁰⁰ + 3115008·2⁴⁰ f ε + 6N f². [ReaderTop §5](ReaderTop2752.md) absorbs this and the honest deletion using the four initial fees. |
| hH1 | a | [HeavyBillParts.hH1_of_inputs](../../src/Uniform2752HeavyBillParts.lean) uses [sweep_row](../../src/Uniform2752LargeSweep.lean), [he_of_counts](../../src/Uniform2752SpillWire.lean), `hH1_of_rows` and `both_le` to give 10⁶ times the large bill ≤ 713.58. |
| Rp, hR, A, B₁–B₄, h₁–h₄, cover | b | [LargeSums §1](LargeSums2752.md) takes Rp equal to the regular probability, A always true and all four sets empty on every argument. hR is reflexive, the four cardinalities vanish and cover has false antecedent. Internal count failures are paid in the prices. |
| h16, h32, h64 | b | [LargePhysical §2](LargePhysical2752.md) and [LargeSums](LargeSums2752.md) price regular once per draw at q = 46–68, 46–72 and 46–73 respectively. The totals equal the caps 1199707, 4037459 and 47150 ticks. |
| rest, hm | b | [LargePhysical §§3–4](LargePhysical2752.md) and [LargeSums](LargeSums2752.md) cover q = 29–45, dates 0–25 and 26–35. Including internal spill gives 388974387 ≤ 390189042 and 9278169 ≤ 9286386 ticks. The Lean early bound permits a further 303597 ticks. |
| hf | b | [LargePhysical §5](LargePhysical2752.md) and [LargeSums](LargeSums2752.md) give 114961936 ticks at dates 36–43. Keep the center coordinate, charge loss on each price and compare the sum at stop 44. All six comparisons use the cited physical estimates and arithmetic tables. |
| hM1, sheet and scale | a | [hM1_of_balance](../../src/Uniform2752LocalFourHM1Fold.lean) gives 10⁶·(5713/4002)·tableCost repairRate ≤ 10375 from retain, joint, late and F+J+L ≤ 4711.5. The security wrappers supply scale 5713/4002 by reflexivity with all other sheet fields zero. |
| F, J, L and hF, hJ, hL | b | [RetainJoint](RetainJoint2752.md), [BandAffine](BandAffine2752.md) and [LatePort](LatePort2752.md) give the choices above. F ≤ 1064.02 and 1432, J ≤ 2135.5 and 2503.3, L = 1144. Use [balance_of_caps](../../src/Uniform2752SecurityInputsBands.lean) or [hM1_of_fold](../../src/Uniform2752LocalFourHM1Fold.lean). |
| retain at Z | a | [fourCheck_joint](../../src/Uniform2752LocalFourJoint.lean) with [sharedReady](../../src/Uniform2754ChainRimWarmMasks.lean), [actualFour_total](../../src/Uniform2752LocalFourNatural.lean) and [retain_natural](../../src/Uniform2752LocalFourM1.lean) take unit 2⁵⁰⁰, direct and terminal bounds. Use Temperature.joint sharedRaw.expand directly. No Current premise. |
| Z direct and retained addition | b | [RetainJoint](RetainJoint2752.md) uses the first column of [RetainDelta](RetainDelta2752.md) under its input and directed arithmetic hypotheses. The 26 ceilings sum to 918182971307 billionths. Book 918.182972 + 105.096406426 = 1023.279378426 before the fee. The replay and audit agree. |
| Natural terminal through q = 5 | a | [measuredBound](../../src/Uniform2754ChainRadiusProofJointShiftJoined.lean) sums measured. The first two vanish by forwardRate. [paidThree](../../src/Uniform2754ChainRadiusProofJointShiftLightPriceThree.lean), [paidFourOnce](../../src/Uniform2754ChainRadiusProofJointShiftLightFourOnce.lean) and [paidFive](../../src/Uniform2754ChainRadiusProofJointShiftLightFiveTotal.lean) give 350957700, 54626071 and 976935797 billionths. |
| Natural terminal q = 6–28 | b | [RetainObligations](RetainObligations2752.md) and [WalkPort](WalkPort2752.md) give the conditional sum 103713886858 billionths. Apply [joinedBound](../../src/Uniform2754ChainRadiusProofJointShiftLightJoined.lean), [joined_eq_sum](../../src/Uniform2754LightJoinedSplit.lean) through 19, then [joined_large](../../src/Uniform2754LightLargeTickets.lean), [flightUpper](../../src/Uniform2754ChainRadiusProofJointShiftLightTop.lean) and [entire](../../src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean) at the late cuts. |
| Walk numerical inputs | c | [Walk](Uniform2754WorkerThreeWalk.md), [Spill](Uniform2754WorkerThreeSpill.md), [HighWalk](Uniform2754WorkerThreeHighWalk.md) and [LastWalk](Uniform2754WorkerThreeLastWalk.md) supply the 69 widths and 162 late stage pairs on paper. [RetainedTerminal §6](RetainedTerminal2752.md) checks the aggregation. Keep projection and spill ceilings separate. |
| Retain replay identification | d | [RetainDelta, input identification](RetainDelta2752.md) and [Walk §1](Uniform2754WorkerThreeWalk.md) condition their calculations on the actual books, menu, terminal moments and weights. The histogram and policy checks alone do not identify all generated inputs to directPrice and finalTicket. |
| joint, plan, positive schedule and dom | b | [BandSchedule](BandSchedule2752.md) and [BandCover](BandCover2752.md) construct the paths and cover on interiorD ∧ Helpers.A. Use [PathsAt.nonneg and PathsAt.dom](../../src/Uniform2752InteriorBandSchedule.lean). Select one minimum guard set before relaxing. |
| Interior helper bounds and spill | a | [Helpers.h₁ through h₄](../../src/Uniform2752InteriorFoldHelpers.lean) and [spill_ceil, spill_ceil_sum](../../src/Uniform2752InteriorFoldSpill.lean) supply the count side of the interior route. This A differs from the constant true large-load A. |
| Trace to Sound | a | [Program.trace_pay](../../src/Uniform2752InteriorBandTracePay.lean), [physical_program](../../src/Uniform2752InteriorBandPhysicalProgram.lean) and [sound_of_programs](../../src/Uniform2752InteriorBandProgramSound.lean) consume the marked trace, physical rows, evaluation and price proofs. |
| Physical Sound and arithmetic comparison | b | [InteriorCheap §§2–6](Uniform2754WorkerThreeInteriorCheap.md) on the [Interior](Uniform2754WorkerThreeInterior.md) and [Fold](Uniform2754WorkerThreeInteriorFold.md) hypotheses uses a single fibre payment, strict guard growth and the 20-bit affine deduction. Ordinary evaluation f ≤ packed Y ≤ old X at the selected predecessor. All 9704 comparisons passed including nine zeros. |
| 75 width/load bounds to affine joint | b | [BandPort §§2–4](BandPort2752.md) specializes [joint_of_route](../../src/Uniform2752InteriorBandRoute.lean) on three widths and q = 4–28. Use f ≤ Y, prove each weighted ceiling and sum 2220773147 + 3752528 spill ticks. This is a replay and proposed port. The old tick proofs prove a different total. |
| Alternative at the Bands cap only | a | [checkTicks, total](../../src/Uniform2752InteriorBandTicks.lean) and [joint_of_kernel](../../src/Uniform2752InteriorBandAssembly.lean) take pos, dom, Sound and Certified against X. [grid_bound](../../src/Uniform2752InteriorBandRoute.lean) converts 2530580843 ticks to J ≤ 2413.35. This bypasses the new tick proofs if using Bands. |
| late, low loads | b | [LatePort §1](LatePort2752.md) matches all twelve width/load totals at 16 bits for q = 3–6 and rewrites by [Six.early](../../src/LateDirectSixBound.lean). The proposed dispatch supplies lo. |
| late, pooled composition | a | [Six.weighted](../../src/LateDirectChecked.lean) takes lo and uses the higher checks. [weightedLate](../../src/Uniform2754ChainLateProofDpWeightedClose.lean) imports [weightedProjection from the shared rows generator](../../generators/Uniform2754ChainLateProofDpSharedRows.py) and takes [weightedIncompleteClosed](../../src/Uniform2754ChainLateProofDpIncompleteClosed.lean). The generated shared rows module is absent from src at this snapshot. The sum 723609753 + 89609654 + 384789314 = 1198008721 fits 1199570944 ticks. [batched_late_le_cap](../../src/Uniform2752LocalFourHM1Caps.lean) gives L = 1144. |

## Missing supplier (d)

Identify the numerical retain inputs with the chosen source functions.
One way to discharge this directly is to prove the 26 Z ceilings of
[RetainJoint](RetainJoint2752.md) and the 69 receipts and 162 stage
pairs of [WalkPort §3](WalkPort2752.md) on the same grid. This avoids
a separate compiler or floating-point correctness premise.

This is the gap between the numerical inputs and the source expressions on this route. I found no additional missing paper step at the interfaces above. The paper rows still need formalization. In particular no assembled
reader, unconditional call floor, six large-load certificates, physical
band instantiation or twelve-case late dispatch is claimed here.
