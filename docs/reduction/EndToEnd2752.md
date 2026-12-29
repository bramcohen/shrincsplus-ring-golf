# From the 2,752-byte images to the security field

Source audit at `8cbb8497e5`. The target is unconditional. The proof below
is conditional on the outstanding inputs in §5. The central theorem already
exists as [security_inputs_bands](../../src/Uniform2752SecurityInputsBands.lean).
It is possible to assemble this field without a new global screen or a call
to the old `Ledger.security`. In particular, the candidate in
[security_of_fits](../../src/Uniform2754LedgerSecurity.lean) has different
images. Paths below are relative to `src/` unless linked.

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
construct the reader of §2 using Completeness and apply the bands theorem
with §3 and the keygen floor. This yields `Certificate s 502029` once
those inputs exist. The number 502029 bounds verification cycles. It never
replaces Q. This choice avoids a circular appeal to the finished certificate.

The following is the call chain, in order from consumer to supplier.

1. `SecurityInputsNarrow.security_inputs_bands` calls
   [Narrow.security_images2752_rankStep](../../src/Uniform2752FinalPProductRootCostV5N.lean)
   with R, M1, H1 and hkg. Bring
   [rankStepHoldsNarrow_fact](../../src/Uniform2752FinalPProductRankSlicesAll.lean)
   into scope. It uses `RankCert.fullSlicesHold` over 21 slices. This closes
   the instance in the bands statement even though `security_inputs_certified`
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
`Coupled`, `SignSplitK`, `DescentK`, it bounds kept real reward by the
sum of the indicators of residual failures, inputs and output-or-scan,
plus 2^128 times the sum of first seed opportunities. For each fixed
exterior, divide by the 2^256 pairs of secret halves. A candidate fixes
one half, leaving at most 2^128 pairs, hence f per opportunity. Use
[fee_sum](../../src/Uniform2752PlayerPathPolicy.lean) to include this
in the input fees. Keep is an indicator in the sum. Renormalizing on
Keep would invalidate the count.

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

[Physical.hM1_of_balance](../../src/Uniform2752LocalFourHM1Fold.lean)
needs the following three actual bounds. The bands caps are simultaneous.

| Input | Required inequality | Cap in μG |
|---|---|---:|
| retain | Σ over Fin 26 of retainedAt ≤ F + 0.123 | F ≤ 1064.02 |
| joint | totalCost exactRows ≤ J | J ≤ 2503.3 |
| late | lateSum ≤ L | L ≤ 1144 |

* **Retained.** [retain_of_table](../../src/Uniform2752TopInputsComposed.lean)
  uses `numerical26` and `retained_exact` for the same guide at cut 26.
  Alternatively [retained_of_warm_terminal_at](../../src/Uniform2752LightWarmTerminal.lean)
  specializes the warm inequality for every due deck to the checked
  natural deck, then substitutes its terminal cap in billionths of μG.
  [WarmCharge](WarmCharge2752.md) gives the paper choice
  958.920 + 103.714 = 1062.634 ≤ 1064.02. Supply the repaired warm
  inequality and terminal certificate on that deck. The 0.123 is added
  once outside F. A terminal bound alone does not pay the direct part.
* **Three, complete, incomplete/D1.** `splitTotal` gives the exact
  decomposition used by [joint_of_classes](../../src/Uniform2752TopInputsComposed.lean).
  Its inputs are `triple` on tripleRows (Y), `other` on otherRows (C)
  and `gap` on gapRows (G). Add their upper bounds to obtain Y+C+G.
  These are row costs, so the equality of finite sums suffices even
  when underlying events overlap. [Stem.D1.checkedInvoice](../../src/Uniform2754IncompleteD1CellCheck.lean)
  is a conditional route for gapRows. The bands proof below covers all
  three together. No separate D1 surcharge or three-grid bill is then due.
* **Joint interior.** [Bands.joint_of_kernel](../../src/Uniform2752InteriorBandAssembly.lean)
  needs one nonnegative schedule with pointwise mass ≥ 1 on
  `interiorD ∧ Helpers.A` for loads 4 through 28, `Sound` and
  `Certified` for the same kernel. `Sound.hX` bounds each mean by its
  certified numerator divided by (16·2^k)^load · 2^200.
  Equivalently the path approach [joint_of_paths](../../src/Uniform2752InteriorBandSchedule.lean)
  requires cover, cost and bill. For each cell the interior indicator
  is bounded by the spill indicator plus the sum of masses. Average
  over the common bucket and target, then multiply by nonnegative W.
  [joint_of_schedules](../../src/Uniform2752InteriorBandTicks.lean)
  supplies the selected grid's tick comparisons and total to
  [joint_of_route](../../src/Uniform2752InteriorBandRoute.lean).
  `Bands.joint_cap` converts 2530580843 ticks to the stated J cap.
  The tick table does not establish that the physical masses fit it.
* **Late.** [late_of_rows](../../src/Uniform2752TopInputsComposed.lean)
  uses [Late.bill](../../src/Uniform2754ChainLateProof.lean) at
  L = 864437447/2^20 ≤ 1144. It needs `cell ≤ ticks` for j = 32…43,
  all widths and loads 3…28. `Late.small` handles lower loads.
  [Late.Rows.Six.verified](../../src/LateDirectChecked.lean) covers
  direct loads 7…28. Its `weighted` still takes `lo` for 3…6 and
  concludes `pooled direct ≤ 723609753`. A pooled inequality cannot
  imply every cell bound. A pooled route must connect the remaining
  late charges and their sum to lateSum, or supply the row premise.

[Bands.balance_of_caps](../../src/Uniform2752SecurityInputsBands.lean)
gives F+J+L ≤ 4711.32 ≤ 4711.5. [deep_le](../../src/Uniform2752LocalFourM1.lean)
uses `lowBill exactValid` to add 0.123 and 9.199, giving ≤ 4720.822
before scaling. With `paired_candidate`, `m1_le_10375_balance` and
`hM1_of_balance` give

    M1 = 10^6 r tableCost(repairRate)
       ≤ (5713/4379) · 2786.815191 + r · 4720.822 < 10375.

This is the reason the caps can move together. The older `top2752'`
requires J ≤ 2034 and `security_inputs_fold` requires J ≤ 2135.5.
Substituting the band cap in either would leave a false cap comparison.

### Large loads

[HeavyBillParts.hH1_of_inputs](../../src/Uniform2752HeavyBillParts.lean)
allows the specialization in `top2752'` independently of the small-load
allocation. Take Rp to be the true regular probability, A always true and
all four exceptional sets empty. Then hR is reflexive, the four cardinal
bounds hold and cover is vacuous. The remaining six inputs are as follows.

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

At the bands interface the open security inputs reduce to R, hkg, the
six large-load inequalities and retain, joint, late. This count uses the
trivial cover in §3. Here is a division of the work below those inputs.

| Suggested owner | Deliverable and acceptance test |
|---|---|
| Keygen execution | Prove hkg for every hash and secret, including aborts. The prefix is 447 + 412·923 + 1 = 380724 raw calls. [keygen_compressions](../../src/Uniform2752KeygenFloor.lean) alone counts blocks. Supply `PrefixCalls` to `hkg_of_prefix`, or prove [OneBlockPlan](../../src/Uniform2752KeygenOneBlock.lean) for the plan in KeyEvidence and apply `hkg_of_oneBlockPlan`. |
| Upper row law | Build the four rows, first passes and common supported record in §2 on [runDomain2752](../../src/Uniform2752RunDomain.lean) or a suitable extension. Verify the conditional hidden-input estimates on that coupling. |
| Player path | Instantiate [coupled_deep](../../src/Uniform2752CoupledDeepRule.lean) with Prescribed, BgForm, OtherDisj, OtherFree and OtherOff. Supply the physical exterior law for the seed count and match every residual event of `pay_cases_keep_g` to the union in §2. |
| Signer and descent | Prove the signing call floor, `SignSplitK`, first inactive issue transfer, history and binding, and `DescentK` on the same kept run. [Action-table row 1](../../src/Uniform2752FinalPExtMeterRates.lean) already carries (1+2^−60) times the ceiling. The physical payment still needs proof. |
| Reader integration | Construct coin, v, adv, amount and the timed channel. Prove safety and decoder identities, the linked-event bound, `cmp` for every requested price and `top` for the literal experiment, with n = gap = 0. Return R uniformly in a,Q. |
| Retained and late | Certify warm and terminal on one repaired guide. Separately discharge the late row bounds or finish the pooled connection described in §3. |
| Interior | Instantiate pos, dom, Sound and Certified for the selected bands, including all three row classes. If using separate invoices instead, supply triple, other and gap with the same joint cap. For D1, `checkedInvoice` needs hasPrices and CellCheck on every relevant nonempty cell. |
| Large-load estimates | Certify h16, h32, h64, rest, hm, hf on the stated live range and common cut. |
| Honest execution | Supply [KeygenPath.keyEvidence](../../src/Uniform2752KeygenPath.lean) with Front and its three numerical checks. Construct SignEvidence and AverageEvidence for the same images. For signer give-up, [rowsCover_of_tail](../../src/SignRowsTail2752.lean) takes ReplayFacts and TailRows. Match these to the actual frame and paid visit. This cover belongs to the honest proof, distinct from the reader's four row laws. |
| Certificate assembly | Import the rank instance, specialize the bands inputs and apply §1. Check the combined certificate under the 24 GiB, 32 MiB and 10 h limits. No build or resource claim follows from this source audit. |

[TopInputs2752](TopInputs2752.md) maps the honest fields in more detail.
[CHECKLIST](../CHECKLIST.md) tracks the underlying estimates and builds.
