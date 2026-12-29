# From the 2,752-byte images to the security field

Source audit at `49c983665f`. The target is unconditional. The proof below
is conditional on the outstanding inputs in §5. The central theorem already
exists as [security_inputs_fold](../../src/Uniform2752SecurityInputsFold.lean).
Treat `top2752'` (different allocation) and `Ledger.security` (different images) as legacy here.

## 1. Statement and order of application

Let s be [Alias29.U2752.images2752](../../src/Images2752.lean). For every
`a : ShrincsGolf.Adversary s.sizes` and every natural Q ≥ 1, prove

    Pr[fun (won, calls) => won = true ∧ calls ≤ Q | s.securityExperiment a]
      ≤ (Q : ENNReal) / 2^127.

This is [Submission.Security](../../src/ShrincsGolf/Statements.lean) with
[SECURITY_BITS](../../src/ShrincsGolf/Parameters.lean) = 127. It bounds the
joint event. There is no division by the chance of fitting the budget.
The whole experiment counts, including keygen, player, signing and final
verification. Write win(a,Q) for its left side.

Use [images2752_certificate_of](../../src/Assembly2752Limits.lean) with
KeyEvidence, SignEvidence and AverageEvidence for these images. Its last
argument receives Completeness from the honest proof. Within that argument
construct the reader of §2 using Completeness and apply the Fold theorem
with §3 and the keygen floor. This yields `Certificate s 502029` once
those inputs exist. The number 502029 bounds verification cycles. It never
replaces Q. This choice avoids a circular appeal to the finished certificate.

### Inputs before composition

Amounts are in μG unless marked. A checked numerical implication still
requires proof of its physical premises. Owners below are suggestions.

| Input | Booked | Evidence at this revision | Owner |
|---|---|---|---|
| R | Every a,Q in the reader range, n = gap = 0 | Conditional payment and transfer in §2. No uniform term for cmp and top on the same data. | Reader, player, signer |
| hkg | ≥ 380724 calls on every run | ≥ 380724 compressions proved, call conversion conditional (§5). | Keygen |
| Rank | All narrow steps | All 21 slice certificates give the instance below. | Product, closed |
| F | 1432 before 0.123 | 1062.634 paper, warm and terminal inputs open. | Retained |
| J | 2135.5 jointly | 2239197523 ticks checked for the table, physical schedule open. | Interior |
| L | 1144 | 1198008721 ticks by composition on paper, twelve cases to port. | Late |
| M1 | 10375 | 108096324908263/10419000000 from the three caps and paired bound. | Small-load assembly |
| H1 | 713.58 | 109·4002/4379 + 520025277/2^20 conditional on the six sums in §3. | Large loads |

### Call chain from consumer to supplier

1. `SecurityInputsNarrow.security_inputs_fold` calls
   [Narrow.security_images2752_rankStep](../../src/Uniform2752FinalPProductRootCostV5N.lean)
   with R, M1, H1 and hkg. Bring
   [rankStepHoldsNarrow_fact](../../src/Uniform2752FinalPProductRankSlicesAll.lean)
   into scope. It uses `RankCert.fullSlicesHold` over 21 slices. This closes
   the instance in the Fold statement even though `security_inputs_certified`
   in that file instantiates a different allocation.
2. `StepsR.Narrow.rootCostV_chosen` supplies the root comparisons to
   [security_images2752_rootCostV](../../src/Uniform2752SecurityImagesRootCost.lean).
   [Columns.tbounds_of_rootCostV](../../src/Uniform2752ColumnsTBoundsCells.lean)
   converts them to three targets on each of 33 chosen cells.
3. [security_images2752](../../src/Uniform2752SecurityImages2752.lean)
   applies [security_of_leaf](../../src/Uniform2752Leaf221Glue.lean) with
   the literal win and reflexive link. For Q < 380724, hkg and
   `security_below_keygen_of` via `machine_experiment` give zero, including
   Q = 1,2. For q = Q−2 > 2^127 use probability ≤ 1. On the remaining
   range 380724 ≤ Q and q ≤ 2^127 it takes R a Q and invokes
   [security_2752_targets](../../src/Uniform2752ColumnsTargets.lean).
   The final rational-to-ENNReal conversion preserves the quotient.
4. The targets feed [security_2752](../../src/Uniform2752Security2752.lean),
   which joins the four row laws, comparison and top inequality of §2 to
   the simultaneous column tests of §4. The join uses
   [witnessed_point2752_36cStoreUAV](../../src/Uniform2752FinalPTopPoint36StoreUAV.lean).
   The ledger actually constructed here is `ledger_point2752LP` inside
   `witnessPinnedUA_of_comparison`.

## 2. One reader for each a,Q

Follow [MachineReader §§1–5](Uniform2754WorkerThreeMachineReader.md).
The following explains the required construction of `Reader2752 a Q`.
Its fields `cmp` and `top` are still inputs. In particular, separate proofs
with different choices of `amount` would leave the theorem inapplicable.

**Machine and source law.** Use a finite D⁺ containing `runDomain2752 a`,
including all judge packets. Eagerly sample the oracle and player tape for
the full run before the budget restriction. Write f = 2^−128, β = 1+2^−80,
N = q−4. At each secret delete failure of honest success for all messages
at cost ≤ f by Completeness. Apply [transferAtKey and idealEqTrial](../../src/Uniform2752MachineTransfer.lean)
to the surviving indicator. For X the indicator of honest success for all
messages and a counted win under the installed law,

    win(a,Q) ≤ f + β E X.

This charges deletion once, before changing measure. No independence of
honest success and the win is required.

Construct Ut, Us, Ub, Uo on top, suffix, branch and owner addresses for
every raw table and secret, with `ft,fs,fb,fo` at depths 3,2,1 and owner.
[law_of_facts](../../src/Uniform2752MaskFirstFacts.lean) converts these
first passes to Laws for `productFail` under
`avgKeys nu (Experiment.original D⁺)`. Construct `RowsPremise` too.
The four decisions must factor through one record, the joint draw must
have exactly this first marginal, and record = keep on its support.
This permits transporting the row decisions to the serviced path.
The Lean top projects the four facts, cmp and top directly. It does
not derive the latter two from `RowsPremise`. See
[UpperLaw §5](Uniform2754WorkerThreeUpperLaw.md).

**Conditional comparison.** Let U denote usable keys, ε = Pr[¬U] ≤ 2^−160,
u = 1−ε. On U take amount(K) to be the conditional mean given K of
4f + T + η at lifetime 2^40. The first four actions each pay f, T is
the sum of suffix fees and η indicates the union of signal and suffix
mark. Charge the fee even on a signal. Off U take amount = 1 and set
suffix variables to zero. Thus

    E_keys amount = 4 f u + E(T+η) + ε.

Use one timed channel, policy and coin law for every row. At fixed tag
average over its fair tape by `posted_pay_ext`, then over tags by their
weights. Nonnegative prices permit the casts through finite means. The
other permitted lifetime q occurs only for q ≤ 2^40, where `Scene.both`
identifies terminal cores. This gives [Comparison.main](../../src/Uniform2752FinalPAveraged.lean)
for every permitted lifetime and row on strong keys. On usable nonstrong
keys use the wide game at 2^40 for `rare`. Its extra count is zero.
The unit choice gives `other`. Both n and gap are identically zero.

**Player and signer.** The finite-sum bridge is
[pay_cases_keep_g](../../src/Uniform2752PlayerPathKeepG.lean). Given
`Coupled`, `SignSplitKG`, `DescentK`, it bounds kept real reward by the
sum of the indicators of residual failures, inputs and output-or-scan,
plus 2^128 times the sum of first seed opportunities. For each fixed
exterior, divide by the 2^256 pairs of secret halves. A candidate fixes
one half, leaving at most 2^128 pairs, hence f per opportunity. Use
[fee_sum](../../src/Uniform2752PlayerPathPolicy.lean) to include this
in the input fees. Keep is an indicator in the sum. Renormalizing on
Keep would invalidate the count.

**Use the pointwise cover before averaging.** The conclusion of
`pay_cases_keep_g` adds the three indicators R, U (input here) and B,
plus the seed allowance J. Covering their union cannot bound their
sum when two fire together. Use the case analysis inside its proof on
one kept positive reward instead. First charge a seed match (IGen),
including a match before a later discrepancy, and stop on that branch.
With no seed match, charge an input hit if present. Otherwise Coupled
excludes RAsk, a signing discrepancy uses SignSplitKG, and in the
remaining case agree_all supplies the agreement needed by DescentK.
On each branch it suffices to exhibit **one** term of the physical
cover below. Off the retained descent case the auxiliary scan list
may be set to [] by `event_nil`. This changes no actual issue log.
Only after this implication average the seed indicator over the full
pair space by the count above, once inside A₀. Do not add J again.

For the actual instantiation, match answers up to the first charged
discrepancy. An active issue must reproduce its opening and update the
same signed list, even on repeats. Keep distinct messages with equal
digests separate. On the residual path the verifier read gives the
whole answer even on reuse. Descent and binding either identify bytes
already issued or force the scan signal. The former excludes a win.
Thus on U the remaining failures must be covered by the following
[union](Uniform2754WorkerThreeMachineReader.md#51-one-union), with
seed hits included in A₀ only once. The path lemma alone does not
establish this physical cover.

    X ≤ 1[¬U] + A₀ + M + A + I + η + Bₗ.

A₀ counts deep, quarter and seed hits, M middle hits, A hidden upper hits,
I the first inactive issue, Bₗ exceptional linked events. Overlap only
increases the right side. Price these on the same unfiltered draw.
At the live-test conditioning, usability is fixed and the tested input
remains hidden. For upper starts reveal only opened evaluations in the
group (at most two starts per leaf). Conditioning on the entire key
here could reveal the tested value. For input fees H₀,H, live middle
tests Z, distinguished asks D⋆ and middle ceiling γ, the required bounds
are

    E A₀ ≤ E H₀,    E A ≤ E H,    E M ≤ γ E Z,
    H₀ + H + γ′ Z + f D⋆ ≤ T,    γ′ = (1+2^−60)γ.
    E I ≤ f E D⋆ + C₀ f E M + δ,    E Bₗ ≤ 6 N f²,
    C₀ = 119808,    δ = 2^−1500 + 3115008 · 2^40 f ε.

The [inactive-issue transfer](Uniform2754WorkerThreeLaunchPrice.md)
needs the projected prefix up to a charge or a middle hit. It does
not require a win on a second extension. Since C₀ f ≤ 2^−60, the
middle debit including this transfer fits γ′. Taking expectations
and substituting the amount identity gives

    E X ≤ E_keys amount − 4 f u + δ + 6 N f².

Indeed 6 N f ≤ 3 and 4ε + δ/f < 2^−97 < 1−1/β. Hence
4 f u ≥ f/β + δ + 6 N f². This absorbs the deletion and the two
remaining errors, giving exactly `top`, win(a,Q) ≤ β E_keys amount.
The subtraction here is ordinary finite real arithmetic before casting.

## 3. Two bills at K = 5713

Use μG = 10^−6 G and, where specified, ticks of 2^−20 μG.
Write r = 5713/4002. In particular H1 below is **before** multiplying
by r, while M1 already includes r.

### Small loads

[Physical.hM1_of_fold](../../src/Uniform2752LocalFourHM1Fold.lean)
needs the following three actual bounds. The Fold caps are simultaneous.

| Input | Required inequality | Cap in μG |
|---|---|---:|
| retain | Σ over Fin 26 of retainedAt ≤ F + 0.123 | F ≤ 1432 |
| joint | totalCost exactRows ≤ J | J ≤ 2135.5 |
| late | lateSum ≤ L | L ≤ 1144 |

* **Retained.** [retain_of_table](../../src/Uniform2752TopInputsComposed.lean)
  uses `numerical26` and `retained_exact` for the same guide at cut 26.
  Alternatively [retained_of_warm_terminal_at](../../src/Uniform2752LightWarmTerminal.lean)
  specializes the warm inequality for every due deck to the checked
  natural deck, then substitutes its terminal cap in billionths of μG.
  [WarmCharge](WarmCharge2752.md) gives the paper choice
  958.920 + 103.714 = 1062.634 ≤ 1432. Supply the repaired warm
  inequality and terminal certificate on that deck. The 0.123 is added
  once outside F. A terminal bound alone does not pay the direct part.
* **Three, complete, incomplete/D1.** `splitTotal` gives the exact
  decomposition used by [joint_of_classes](../../src/Uniform2752TopInputsComposed.lean).
  Its inputs are `triple` on tripleRows (Y), `other` on otherRows (C)
  and `gap` on gapRows (G). Add their upper bounds to obtain Y+C+G.
  These are row costs, so the equality of finite sums suffices even
  when underlying events overlap. [Stem.D1.checkedInvoice](../../src/Uniform2754IncompleteD1CellCheck.lean)
  is a conditional route for gapRows. The Fold proof below covers all
  three together. No separate D1 surcharge or three-grid bill is then due.
* **Joint interior.** [InteriorFold.joint_of_route](../../src/Uniform2752InteriorFoldRoute.lean)
  needs one schedule, nonnegativity pos, domination dom on
  `interiorD ∧ Helpers.A` at loads 4…28 and hX bounding each mean by
  caseX divided by (16·2^k)^load · 2^200. For dom it suffices to select
  a member with mass at least one per covered draw by `joint_of_choice`.
  Outside Helpers.A pay the spill once. Inside it the sum of nonnegative
  masses dominates the indicator even if several cases qualify.
  Average over the common bucket and target, multiply by nonnegative W
  and sum. [joint_of_schedules](../../src/Uniform2752InteriorFoldJoint.lean)
  uses [caseT and case_total](../../src/Uniform2752InteriorFoldTicks.lean).
  The [paper sum](Uniform2754WorkerThreeInteriorFold.md) is 2239184196
  ticks. [Separate ceilings](Uniform2754WorkerThreeInteriorFoldPlan.md)
  add 13327, leaving 36525 under 2239234048. The table check does
  not establish that the physical schedule fits caseX.
* **Why joint matters.** There are no individual Y,C,G caps in Fold.
  [Three.aggregate](../../src/Uniform2754ChainThreeInvoice.lean) needs
  Invoice for the [separate target](../../src/Uniform2754ChainPhysicalInvoiceBudget.lean)
  1870.230649. [CompleteBand](CompleteBand2752.md) reports 289527734
  ticks against 376.549258 on paper. The D1 invoice above concludes
  508.13 conditionally. Even the three separate ceilings sum to
  2754.909907, above J. They cannot replace the joint proof.
* **Late.** Use the pooled proof below at L = 1144. The alternative
  [late_of_rows](../../src/Uniform2752TopInputsComposed.lean) takes
  individual cell inequalities. A pooled inequality need not imply them.

#### Late from the twelve small cells

[Late.Rows.Six.weighted](../../src/LateDirectChecked.lean) already uses
`verified` for loads 7…28. Its remaining `lo` bounds the full sum of
PooledRows.charge over dates for each width and load 3…6. The following
are the [Six.ticks](../../src/LateDirectSixFees.lean) entries at indices
2…5. [Six.early](../../src/LateDirectSixBound.lean) equates these to
directTicks on this range.

| Width | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|
| 16 | 78 | 745299 | 3870819 | 8189112 |
| 32 | 6 | 39544 | 596996 | 2774833 |
| 64 | 1 | 320 | 8515 | 109062 |

Port the six cases of [earlyPrice](../../src/Uniform2753Early.lean)
(all load 3, widths 16 and 32 at load 4, width 16 at load 5) and
the complementary six of [sixCells](../../src/Uniform2753ThroughSix.lean).
Each displayed integer agrees with the conclusion used in the matching
case after rewriting tailOffer. Specialize the same total lemma at 16
and reduce the right side with Six.early and the table, without importing
the older target. This matters because Uniform2753Tail is absent here.
The comparison of all twelve literals is a source check. The port must
still elaborate with the underlying totals available.

Thus `Six.weighted lo` supplies 723609753 ticks. By
[pooled_split](../../src/Uniform2754ChainLateProofDpPooled.lean) the
other summands are projected and incomplete. Use `weightedProjection`
from [the shared rows generator](../../generators/Uniform2754ChainLateProofDpSharedRows.py)
and [weightedIncompleteClosed](../../src/Uniform2754ChainLateProofDpIncompleteClosed.lean).
[weightedLate](../../src/Uniform2754ChainLateProofDpWeightedClose.lean)
combines them by addition, since

    723609753 + 89609654 + 384789314 = 1198008721 ≤ 1199570944.

[batched_late_le_cap](../../src/Uniform2752LocalFourHM1Caps.lean)
converts the last ceiling divided by 2^20 to 1144. This proves the
paper implication for lateSum, which is Edge.late times 10^6. Include
the generated direct fees and shared rows when checking the composition.

#### Small-load total

`fold_caps_balance` gives F+J+L ≤ 1432+2135.5+1144 = 4711.5.
[deep_le](../../src/Uniform2752LocalFourM1.lean)
uses `lowBill exactValid` to add 0.123 and 9.199, giving ≤ 4720.822
before scaling. With `paired_candidate`, `m1_le_10375_balance` and
`hM1_of_balance` give

    M1 = 10^6 r tableCost(repairRate)
       ≤ (5713/4379) · 2786.815191 + r · 4720.822 < 10375.

The [bands variant](../../src/Uniform2752SecurityInputsBands.lean)
instead books F = 1064.02 and J = 2503.3. Its tick ceiling 2530580843
exceeds the Fold ceiling. It requires changing both caps and using its
own theorem, even though the same balance argument applies.

### Large loads

[HeavyBillParts.hH1_of_inputs](../../src/Uniform2752HeavyBillParts.lean)
allows a trivial cover. Take Rp to be the true regular probability, A always true and
all four exceptional sets empty. Then hR is reflexive, the four cardinal
bounds hold and cover is vacuous. The remaining six inputs are below. [DeepSweep](DeepSweep.md) gives the
three width bounds on paper for a majorant, hence also for the true
probability by nonnegative weights. [DeepFull](Uniform2754WorkerThreeDeepFull.md)
reports 388974387 and 9278169 ticks for rest and hm. [DeepFinal](DeepFinal.md)
reports 114961936 for hf including its census loss. These paper bounds
still require physical Lean proofs.

| Input | Weighted sum in ticks | Ceiling |
|---|---|---:|
| h16, h32, h64 | sweepSum Rp at k = 0,1,2 respectively | 1199707, 4037459, 47150 |
| rest | j = 0…25 | 390189042 |
| hm | j = 26…35 | 9286386 |
| hf | j = 36…43 | 114961936 |

[large_cut](../../src/Uniform2752LargeCut.lean) restricts to live loads
28 < n < edgeCut k. The deep dates are disjoint by `deepSum_ind`.
For n ≥ 46 [union_le_regular and sweep_row](../../src/Uniform2752LargeSweep.lean)
give 5284316 ticks by summing the three width bounds. For n < 46
`union_split` pays ¬A once, dates below 36 intersected with A, and
the last eight dates unrestricted. This also works for a nontrivial
cover because any realization missed by the restricted terms either
fails A or has a final hit. Use the same A in rest and hm. With the
trivial choice use unrestricted estimates as in [DeepFull](Uniform2754WorkerThreeDeepFull.md).
`he_of_counts` still allows 303597 spill ticks, so early costs at most
390492639 ticks. Nonnegative weights preserve each inequality.
`large_note` sums the four rows to 520025277 ticks. `both_le` uses
`Duo.scheduled109` for the paired term. Thus `hH1_of_rows` gives

    H1 = 10^6 largeBill(coreHeavy)
       ≤ 109 · 4002/4379 + 520025277/2^20 ≤ 713.58.

## 4. How the two bills reach the probability

[Targets](../../src/Uniform2752ColumnsTargets.lean) provides colMean,
colFee and colDiag for the **same** cell data. In `security_2752`,
`qMean_eq`, `qFee_eq` and `tableCost_add` add repairRate once to
each of two separate tests. In μG the tests are

    mean      ≤ 10375 + 29625 = 40000
    regular   ≤ 10375 + 9625  = 20000
    high      ≤ r (713.58 + 92 + 2·10^−10) ≤ 1150
    diagonal  ≤ 7046.28 = 0.36 · 19573.

The fee column already includes the header reserve
30980811/151000000000000 G. Only regular and high share the 21150
pool. Mean and diagonal are independent requirements on the same
window. [witnessed_point2752_at92CellsSTUA](../../src/Uniform2752FinalPTopPoint36CellsTrueUA.lean)
uses `mean_cells`, `regular_cellsT`, `high_point2752_92` and
`hF_point2752`. Pinning identifies both actual laws when applying
[Window.boundOffAT](../../src/Uniform2752FinalPWitnessOffsetAPinnedSTrueUA.lean).

[witnessPinnedUA_of_comparison](../../src/Uniform2752FinalPWitnessUA.lean)
takes pay = amount − gap = amount. Strong keys use the short bound
for q < 380688 and a pinned window otherwise. Here q ≥ 380722,
so only the window is reached. Usable nonstrong keys pay at most
three times the allowance, unusable keys at most one. Integrate over
the original key law. With α = allowanceAt(q) and m = Refined.massBound,
`Refined.blend` gives E pay ≤ (1+3m)α + 2^−160 by bounding the strong
contribution by α and the other two by their mass bounds times their
respective ceilings. No distribution conditioned on a win enters.

The zero gap permits adding q · perAction and the reader top permits
adding 2^−132 by nonnegativity. [Final2754.mixed_horizon and horizon](../../src/Uniform2754FinalOuter.lean)
now give

    win(a,Q) ≤ 2^−132 + β ((1+3m)α + 2^−160 + q (17 f² + 4/2^272))
             ≤ Q/2^127.

The generic horizon works for Q ≥ 3. The exact floor split in §1
finishes the quantifiers.

## 5. Remaining work by proposed owner

At the Fold interface the open security inputs reduce to R, hkg, the
six large-load inequalities and retain, joint, late. This count uses the
trivial cover in §3. Here is a division of the work below those inputs.

| Suggested owner | Deliverable and acceptance test |
|---|---|
| Keygen execution | Prove hkg for every hash and secret, including aborts. The prefix is 447 + 412·923 + 1 = 380724 raw calls. [keygen_compressions](../../src/Uniform2752KeygenFloor.lean) alone counts blocks. Supply `PrefixCalls` to `hkg_of_prefix`, or prove [OneBlockPlan](../../src/Uniform2752KeygenOneBlock.lean) for the plan in KeyEvidence and apply `hkg_of_oneBlockPlan`. |
| Upper row law | Build the four rows, first passes and common supported record in §2 on [runDomain2752](../../src/Uniform2752RunDomain.lean) or a suitable extension. Verify the conditional hidden-input estimates on that coupling. |
| Player path | Instantiate [coupled_full](../../src/Uniform2752CoupledRest.lean) with gate identification, GateDisj, Prescribed, BgForm, TableWord and Background. Supply the physical exterior law for the seed count and match every residual event of `pay_cases_keep_g` to the union in §2. |
| Signer and descent | Prove the signing call floor, `SignSplitKG`, first inactive issue transfer, history and binding, and `DescentK` on the same kept run. [Action-table row 1](../../src/Uniform2752FinalPExtMeterRates.lean) already carries (1+2^−60) times the ceiling. The physical payment still needs proof. |
| Reader integration | Construct coin, v, adv, amount and the timed channel. Prove safety and decoder identities, the linked-event bound, `cmp` for every requested price and `top` for the literal experiment, with n = gap = 0. Return R uniformly in a,Q. |
| Retained and late | Certify warm and terminal on one repaired guide. Port the twelve small-load cases and check the pooled composition in §3. |
| Interior | Instantiate sched, pos, dom and hX for Fold, including all three row classes. If using separate invoices instead, supply triple, other and gap with the same joint cap. For D1, `checkedInvoice` needs hasPrices and CellCheck on every relevant nonempty cell. |
| Large-load estimates | Certify h16, h32, h64, rest, hm, hf on the stated live range and common cut. |
| Honest execution | Supply [KeygenPath.keyEvidence](../../src/Uniform2752KeygenPath.lean) with Front and its three numerical checks. Construct SignEvidence and AverageEvidence for the same images. For signer give-up, [rowsCover_of_tail](../../src/SignRowsTail2752.lean) takes ReplayFacts and TailRows. Match these to the actual frame and paid visit. This cover belongs to the honest proof, distinct from the reader's four row laws. |
| Certificate assembly | Import the rank instance, specialize the Fold inputs and apply §1. Check the combined certificate under the 24 GiB, 32 MiB and 10 h limits. No build or resource claim follows from this source audit. |

[TopInputs2752](TopInputs2752.md) maps the honest fields in more detail.
[CHECKLIST](../CHECKLIST.md) tracks the underlying estimates and builds.
