# Two physical bills at K = 5713

> **Walk update.** The sensitivity table below uses two superseded Walk
> inputs. Its arithmetic is conditional on those inputs.
> See [Refined Walk bills](Uniform2754WorkerThreeWalkBill2752.md).

**Conditional paper argument and integer replay at `39223c7eba`.**
The two conclusions are exactly the inputs of
[security_images2752_rankStep](../../src/Uniform2752FinalPProductRootCostV5N.lean).

    hM1    10^6 · (5713/4002) · tableCost repairRate ≤ 10375
    hH1    10^6 · largeBill coreHeavy ≤ 71358/100.

Three changes shorten the proof.

* Use [Bulk.retain_natural](../../src/Uniform2752LocalFourM1.lean) with
  the joint word price Z. This removes the shift comparison and
  `Current` from the retained input. It still needs a price for Z
  and a bound on the natural terminal deck.
* Sum the affine numerators **within each width and load**. This
  leaves 75 comparisons to the original `tickSum` or to 75 smaller
  ceilings. It removes the need to install new per-case ticks.
  The original per-case `hX` route also works under §3's stronger
  assumptions.
* For large loads use [Helpers.A](../../src/Uniform2752InteriorFoldHelpers.lean)
  also in `hH1_of_inputs`. The original First sum on A fits `rest`
  with two ticks to spare. This removes the refined exit bracket and
  the middle exceptional-event calculation of
  [DeepFull](Uniform2754WorkerThreeDeepFull.md).

The [replay](scripts/Uniform2754WorkerThreeSplitAudit2752.py)
checks the arithmetic. Its tables remain conditional on the physical estimates. The
references below identify declarations in the source tree. No Lean
build or change to the proof library is part of this calculation.

## 1. One probability law and the two cuts

Fix k = 0,1,2, u = 16 · 2^k and load q. Use the independent
uniform helper bucket and target of [prob](../../src/Uniform2752LargeCut.lean).
Write Eⱼ for [deepAt j](../../src/Alias29ContactsPartition.lean).
Its first-date test requires neither Direct nor Immediate at j,
and at least one at every earlier slot, by
[First](../../src/Alias29ContactsRepair.lean). Two different Eⱼ
cannot both hold. Put

    T = 2^20,   W = T · 10^6 · npos k · Load.common k q · Load.unitCap k.

[occurrenceCost](../../src/Alias29ContactsPartition.lean) has already
multiplied the indicator average by the unit cap.
[commonPrice](../../src/Alias29Normalize.lean) has the other two
factors npos and common. Using q = i.val+1 at low loads and q = i+1
in [unscaled](../../src/Alias29Heavy.lean) therefore gives the same
W on passing to ticks. In particular W multiplies a probability,
never an occurrence cost. The checker compares all 213 positive
width and load weights below the three cuts.

[lowSplit and coreSplit](../../src/Alias29Balance.lean) give the
following exact accounting, before applying any upper bounds.

| q | Dates | Deep payment |
|---|---|---|
| 1–2 | 0–43 | Zero by [actual_split](../../src/Uniform2754FinalOccurrence21.lean) and its tiny case |
| 3–28 | 0 | [Edge.checked](../../src/Uniform2754OutsideTripleEdgePrice.lean), at most 9.199 µG |
| 3 | 1–27 | At most zero by [Physical.tiny](../../src/Uniform2754ChainPhysicalInvoice.lean) |
| 4–28 | 1–27 | J for `totalCost exactRows` |
| 3–28 | 28–31 | F + 0.123 for the sum of [retainedAt](../../src/Uniform2754FinalLoads21.lean) |
| 3–28 | 32–43 | L for `lateSum`, including zero contributions at smaller loads in its definition |
| 29–45 | 0–43 | First on A, a single spill and an unrestricted final sum (§4) |
| 46 through 68, 72, 73 respectively | 0–43 | One regularity estimate per pair |

The low bill adds the shallow part. The high bill adds the
shallow **and direct** parts via `during bothRate`. The range
of 98 in the high sum is intersected with 28 < q < edgeCut k.
The upper cuts are strict. No additional tail charge belongs in
`hH1`. The low and high bills have different scalings in the final
theorem.

Here is the relation to the [older receipt](CandidateObligations.md#common-receipt).
[splitTotal](../../src/Uniform2754ChainPhysicalInvoiceSplit.lean)
is an equality. The three actual totals for triple, other and gap
add to J's left side. Shape 3 takes precedence, then
[minor](../../src/Uniform2754OutsideTripleResidualSplit.lean)
(short but no triple), then [long](../../src/Uniform2754OrdinarySplit.lean)
(full but no short cover), then [gap](../../src/Alias29ContactsDeepSplit.lean).
Short means some complete cover with at most nine markers.
[lowBill](../../src/Uniform2754ChainPhysicalInvoiceBudget.lean)
with `exactValid` accepts the joint sum. It does not use a pinned
block charge for individual classes. Nor does the new retained bound
imply [ReceiptCut.table](../../src/Uniform2752Receipt.lean).
[localFour](../../src/Uniform2752LocalFourCost.lean) takes a minimum
with `netComputed`, so the available inequality goes the wrong way
for that inference. The two routes meet at `actualFour`.

## 2. Retained and late inputs

Write H = 2^500, V = sharedRaw.expand and P = Adjusted.directPrice H.

    Z = fun _ q d => PhysicalSum.ChainRim.Temperature.joint V q d
    Xshift = fun _ q d => V.shifted q d.

Use [RetainJoint](RetainJoint2752.md) for the application at F = 1023.28.
Assume P(Z) ≤ D₀ and dutyPrice (Radius.naturalDeck gridUnit) ≤ T₀.
With `unit := H` the conclusion of `Bulk.retain_natural` is exactly

    Σ i : Fin 26, retainedAt i ≤ D₀ + T₀ + 123/1000.

Indeed [jointValid1 and fourCheck_joint](../../src/Uniform2752LocalFourJoint.lean)
give the check for Z. [four_at_natural_four](../../src/Uniform2752LocalFourNatural.lean)
uses `sharedReady` and `Radius.naturalChecked`, prices the first
three bands with that check and the others by the loss deck, and
applies `combinedPrice`. Then `actualFour_total` uses
[localFour26](../../src/Uniform2752LocalFourLedger.lean) once.
Rewriting `retained_exact` cancels 10^6. This is a separate
application of the joint word price from the installed Xshift
calculation of [RetainObligations](RetainObligations2752.md).
No equality of the two prices is used.

There are two sufficient inputs for D₀. Prove the direct Z upper
bound 918.182972 of [RetainDelta §1](RetainDelta2752.md), or supply
the witnesses of [direct_of_loads](../../src/WarmDirect2752.lean)
to use 958.914184783. Both refer to the displayed Z at H. The
directed numerical evaluation is still a paper input. The alternative
requires its load witnesses. Neither choice needs a bound on
P(Xshift) − P(Z).

For T₀ use the full natural Walk inequalities in RetainObligations
or its backup with the three direct measured bounds. At q ≥ 20
[joined](../../src/Uniform2754ChainRadiusProofJointShiftLightJoined.lean)
unfolds to measured, so a table of subtotals alone leaves an
implication to prove. The four combinations give F **before** the fee.

| D₀ | All Walk, T₀ = 103.713903664 | Direct at q = 3–5, T₀ = 105.096406426 |
|---:|---:|---:|
| 918.182972 | 1021.896875664 | 1023.279378426 |
| 958.914184783 | 1062.628088447 | 1064.010591209 |

For L take [LatePort](LatePort2752.md) at the same loads.
[Six.weighted](../../src/LateDirectChecked.lean) needs the twelve
low-load comparisons. [weightedLate](../../src/Uniform2754ChainLateProofDpWeightedClose.lean)
takes its direct bound and
[weightedIncompleteClosed](../../src/Uniform2754ChainLateProofDpIncompleteClosed.lean).
The sum 723609753 + 89609654 + 384789314 = 1198008721 is within
1199570944 ticks. This gives L ≤ 1144 via the batched bound.
The high-load final term in §4 is a different sum.

## 3. The joint interior comparison

Fix one of the 75 pairs, q = 4,…,28. Let A be Helpers.A and
E = interiorD ∧ A, using [interiorD](../../src/Uniform2752InteriorFoldSum.lean).
Write D = u^q · 2^200. Use the same selected plan throughout. A case
c is (branch, cap, first date), with [previous](../../src/Uniform2752InteriorBandAssembly.lean)
computed in that branch and date. In this section Xᶜ is the original
`xOf (bandsAt k q) c`, Yᶜ is the affine upper evaluation, and fᶜ is
the ordinary integer program output at that predecessor.

### From the physical input to a sum

Use the nonnegative [PathsAt](../../src/Uniform2752InteriorBandSchedule.lean)
schedule of [BandSchedule](BandSchedule2752.md) and its
[pointwise cover](BandCover2752.md). Keys must be valid at nonzero
mass. Extend by the empty schedule outside the specified loads.
On E, `PathsAt.dom` bounds one by the sum of the schedules over the
selected cases. Off E nonnegativity suffices. For each c write mᶜ
for the **unconditioned** bucket and target average of its schedule.
Averaging first gives

    Pr[E] ≤ Σ_c mᶜ.

The necessary upper input is

    D · Σ_c mᶜ ≤ Σ_c fᶜ.                                        (1)

Here is a sufficient way to prove it. Price each description by
its own double average, as in [InteriorCheap §5](Uniform2754WorkerThreeInteriorCheap.md#5-sound-and-the-ordinary-integer-program).
Use `PathsAt.average`. For a given c, group all its members with
a given trace before comparing D times their total price to
`Program.charge`. The conversion from the full product uses
[trace_pay](../../src/Uniform2752InteriorBandTracePay.lean),
including the exit mark at predecessor zero. Sum over traces using
[fiber_bound](../../src/Uniform2752InteriorBandTraces.lean).
Under the physical row checks, recurrence and successful evaluation
`inputs.roundedValue = some fᶜ`,
[Checked.value_bound](../../src/Uniform2752InteriorBandProgram.lean)
then gives D mᶜ ≤ fᶜ. Summing proves (1).

This step keeps the same masses in the lower and upper estimates.
A price for one representative of a trace would leave the other
members unpaid. An upper evaluation fᶜ ≤ Yᶜ cannot replace an
equality to `some Yᶜ` in [BandProof.eval](../../src/Uniform2752InteriorBandProgramSound.lean).
One can use the actual fᶜ in that field and compare afterwards.
These are proof obligations beyond the numerical replay.

### Two ways to use the original table

**By pair.** Supply the 75 inequalities

    W · Σ_c fᶜ ≤ D · b(k,q).                                    (2)

The right side uses a single tick allowance b per pair. For an
integer comparison write W = a/d with d > 0. Check
a · Σ fᶜ ≤ d · D · b, or compare the integer sum to
⌊d D b/a⌋ since a > 0. Combining (1) and (2) gives
W · Pr[E] ≤ b. This is precisely `hcs` in
[joint_of_rows](../../src/Uniform2752InteriorFoldRows.lean).
Use Helpers.A, B₁,…,B₄, h₁,…,h₄ and cover as in
[joint_of_route](../../src/Uniform2752InteriorBandRoute.lean),
`sp = spillTicks`, [spill_ceil](../../src/Uniform2752InteriorFoldSpill.lean)
and `cs = b`, casting the two natural totals to rationals.

First choose b = [tickSum](../../src/Uniform2752InteriorBandTicks.lean).
The theorem `totalNat` gives the last argument after casting and
distributing the cast through the two sums and the condition. The
result is T · totalCost exactRows ≤ **2530580843**. No comparison
to individual Xᶜ or installation of Yᶜ as a new tick table is
needed for this implication. In particular a zero Xᶜ imposes no
separate zero-mean condition in (1)–(2).

For a smaller scalar table take b = ⌈W · Σ Yᶜ / D⌉, the first
table below. Under Σ fᶜ ≤ Σ Yᶜ this satisfies (2) by construction.
These b sum to **2220768243**. With the same 3752528 spill ticks
the result is **2224520771**. This saves 4904 ticks against separate
affine ceilings. Every b fits its original `tickSum`, with least
difference 31 at (32,4). The smaller total needs its own 75-entry
sum check. The original `totalNat` only supplies the original total.
The replay also prints the two alternative thresholds in (2).

**By case, if using hX.** Use the stronger, individual bounds
D mᶜ ≤ fᶜ of the sufficient proof of (1). For each c require
fᶜ ≤ Yᶜ ≤ Xᶜ. Then

    mᶜ ≤ fᶜ / D ≤ Yᶜ / D ≤ numerator k q c / D.

This is `hX` of [Bands.joint_of_schedules](../../src/Uniform2752InteriorBandTicks.lean).
Equivalently take `Sound` for the actual kernel and
`Certified` by transitivity in [joint_of_kernel](../../src/Uniform2752InteriorBandAssembly.lean).
Use [BandPort](BandPort2752.md) for the key and predecessor
checks. A smaller total alone would not prove this individual
comparison. This route retains all original tick checks and gives
the same **2530580843** as the first choice above.

The affine replay checked fᶜ ≤ Yᶜ ≤ Xᶜ at all 9704 keys. The nine
original zero numerators have q = 4, branch false, cap 4, predecessor
zero and j = 1,…,4−k. All nine have fᶜ = Yᶜ = 0. At positive
Xᶜ the largest Yᶜ/Xᶜ is below 941740/10^6 at group 1988, cap 4.
A missing lookup or failed evaluation is never counted as a zero.
Both uses of the table still require the physical estimates and a
proof of the relevant integer comparison.

### Low bill

With the original ticks, [grid_bound](../../src/Uniform2752InteriorBandRoute.lean)
gives J ≤ 2413.35. Every F in §2 fits
[security_inputs_bands](../../src/Uniform2752SecurityInputsBands.lean)
at F ≤ 1064.02, J ≤ 2503.3, L ≤ 1144. Alternatively the smaller
75-entry total fits [security_inputs_fold](../../src/Uniform2752SecurityInputsFold.lean)
at F ≤ 1432, J ≤ 2135.5, L ≤ 1144. This also accommodates the
separate installed Xshift input if used.

For either choice [hM1_of_balance](../../src/Uniform2752LocalFourHM1Fold.lean)
uses F + J + L ≤ 4711.5. The paired quote is already on the
4379/4002 scale by [paired_candidate](../../src/Uniform2752M1.lean).
Thus the final upper bound for hM1 is

    (5713/4379) · 2786.815191 + (5713/4002) · (4711.5 + 0.123 + 9.199)
      = 108096324908263 / 10419000000 < 10375.

At L = 1144 and the two higher F values in the right column of
§2, the available **total** extra ticks over 2530580843 in the
balance are 137227839 and 94518067 respectively. Using this extra
room directly requires the balance test, since the separate caps
are more restrictive.

## 4. Use the same count test above load 28

Use [hH1_of_inputs](../../src/Uniform2752HeavyBillParts.lean).
For all k and q put Rp k q = Pr[Event.regular k a r]. Then
`hR` is reflexive. By [union_le_regular](../../src/Uniform2752LargeSweep.lean)
the 78 pairs at q ≥ 46 need only the three [Sweep](DeepSweep.md)
sums 1199707, 4037459 and 47150 ticks. This pays for all dates at
these pairs once.

For A, B₁,…,B₄, h₁,…,h₄ and cover use the corresponding
[InteriorFold.Helpers](../../src/Uniform2752InteriorFoldHelpers.lean)
definitions and theorems verbatim. Each is quantified over arbitrary n.
To see that A is precisely the permanent test of
[First §8](Uniform2754WorkerThreeEarlyFirst.md#8-positive-word-calculation-and-rounding),
fix the target r. The first three sets count equal-site labels at
0, 4 and 8+4b for 0 ≤ b < 10. The fourth set is the union for
t = 4b,…,4b+3, 0 ≤ b < 11, of labels at the other parent
(site r t + 1024 + turn r t) mod 2049 taking the opposite bit.
These are exactly the arrivals, by [Sites §1](Uniform2754WorkerThreeEarlySites.md).
A helper cannot arrive twice within one block by Sites §3.
[Spill.hits](../../src/Uniform2752SpillTail.lean) counts helper
indices, even if two tickets agree. The permitted maxima are
33, 18, 12 and 14. A tests the entire draw. Its definition does not change with the
proposed first date.

For each of the 51 remaining pairs, 29 ≤ q ≤ 45, use the same
A for the early and middle sums. Pointwise use

    1[⋃ Eⱼ] ≤ 1[¬A] + Σ_(0≤j<26) 1[Eⱼ ∧ A]
                      + Σ_(26≤j<36) 1[Eⱼ ∧ A] + Σ_(36≤j<44) 1[Eⱼ].

The last sum may include exceptional draws again. Its comparison
is unrestricted. This is exactly the split of
[Large §1](Uniform2754WorkerThreeLarge.md#1-the-cut-and-the-probability-space)
and [large_rows](../../src/Uniform2752LargeCut.lean).

### Separate the early charge before rounding

Write S for [spillS](../../src/Uniform2752SpillRows.lean) and p for
[early.low](scripts/Uniform2754WorkerThreeEarly.py) on the original
exit brackets. In First Lemma 11 the exceptional event is paid
before expanding the retained schedules. The program returns the sum

    p = S + r,       Σ_(0≤j<26) Pr[Eⱼ ∧ A] ≤ r,

where r is its nonnegative schedule numerator divided by u^q · 2^200.
This identifies r inside a computed upper expression. Subtracting S
from a bound on the physical union alone would be invalid.

Recomputing ⌈W r⌉ for every pair gives the second table below.
Summing by width gives

    211593116 + 176913721 + 1682203 = 390189040 ≤ 390189042.

Here is also a short check using just one recomputed row and
the published total Σ ⌈W p⌉ = 390492639. In exact arithmetic
303596.06 < Σ W S < 303596.07. Hence subtracting the spill ceiling
303597 from that total would round in the wrong direction. At (32,30),

    34802452.01589 < W p < 34802452.01590.

The ceiling difference at this pair is greater than 0.98. All the
other differences are nonnegative. It follows that

    Σ W r = Σ ⌈W p⌉ − Σ (⌈W p⌉ − W p) − Σ W S
          < 390492639 − 0.98 − 303596.06 = 390189041.96.

Either argument supplies `rest` under the First comparison.
[he_of_counts](../../src/Uniform2752SpillWire.lean) inserts 303597 once
using the four helper bounds. It gives the original `he` ceiling.
For a direct application of `hH1_of_rows` the original sum of
⌈W p⌉ already supplies `he`, with no subtraction at all.

### Remaining high inputs

* **hm.** Take 9286386 ticks on A from [Large §§2–3](Uniform2754WorkerThreeLarge.md).
  The same restrictions apply at all ten dates. No additional
  payment on ¬A is needed. The unrestricted construction in
  [LargePhysical §4](LargePhysical2752.md#4-removing-t) is useful
  if one separately chooses A always true.
* **hf.** Use the unrestricted [DeepFinal](DeepFinal.md) bound.
  The dates 36–39 include the 205 ticks beyond the first eight
  labels. Dates 40–43 use the comparison for the entire sum.
  Thus 114961731 + 205 = 114961936. Changing A has no effect on hf.

The four inputs give 5284316 + 390492639 + 9286386 + 114961936
= 520025277 ticks at [large_note](../../src/Uniform2752LargeCut.lean).
The unscaled [both_le](../../src/Uniform2752HeavyBillParts.lean)
therefore gives

    10^6 · largeBill coreHeavy ≤ 109 · 4002/4379 + 520025277/T < 713.58.

The individual constants are arguments of the fixed theorem.
For a new allocation use `large_rows`, `coreSplit` and `both_le`
directly. The largest sufficient whole-tick total with this bound
on both is ⌊(713.58 − 109 · 4002/4379) T⌋ = 643788026.
Keeping the first three ceilings would permit 238724685 for the
last eight dates. This arithmetic does not supply a new physical
estimate or relax the types of `hH1_of_inputs`.

Finally the ledger here uses the same law at every appearance of
a given pair. The reader R in the outer theorem is separate.
[ReaderAssembly](ReaderAssembly2752.md) requires its own shared
preparation for cmp and top. Neither bill constructs that reader
or the key-generation floor.

## 5. Reproduction

Run from the repository root with Python 3.11 or later and
assertions enabled. The short check reads both tables below,
the original `tickSum` and `spillTab`, and the numerical inputs
in the cited notes. It checks the weights against the pooled
rows, compares selected source expressions and recomputes
(32,30) in §4. The source checks detect changes in those
expressions. They do not elaborate Lean.

```sh
check=docs/reduction/scripts/Uniform2754WorkerThreeSplitAudit2752.py
python3 -IB "$check"
```

The expected output is

```text
Common weights 213 low 84 high 129
Interior pairs 75 old 2530580843 pooled affine 2224520771 saved 4904
Conditional balances 4 late ticks 1198008721 M1 at cap 108096324908263/10419000000
Capped Early 390189040 room 2 large_note 520025277
```

To reconstruct both tables, use the affine profile of
[InteriorCheap §8](Uniform2754WorkerThreeInteriorCheap.md#8-replay-and-tick-files).
If its four verified files are already available, set work to their
parent directory above `affine/` and omit the generation step.

```sh
set -eu
check=docs/reduction/scripts/Uniform2754WorkerThreeSplitAudit2752.py
driver=docs/reduction/scripts/Uniform2754WorkerThreeInteriorCheap.py
work=$(mktemp -d)
python3 -IB "$driver" --profile affine --work "$work"
python3 -IB "$check" --early --affine "$work" --thresholds
for i in 0 1 2 3; do
    python3 -IB "$check" --affine "$work" --scalar "$i"
done
```

`--affine` checks the four hashes and matches every group and cap
to the selected plan, its predecessor and its original X and ticks.
It checks Y ≤ X and both ceiling conventions. `--thresholds`
prints u, q and the original and smaller integer limits of (2).
The four scalar runs check f ≤ Y using the ordinary advances on
unshifted children. Their coverage is 2633, 2372, 2347 and 2352
cases in the load order of InteriorCheap. Their digests use
`i e f Y` lines and agree with
[InteriorCheapCheck](scripts/Uniform2754WorkerThreeInteriorCheapCheck.py)
at `--profile affine`. The load shards differ from the storage
parts, which use i modulo four.

`--early` checks every early ceiling from the original schedule
expression on A and also recovers the original 390492639 total
with the spill. The SHA-256 of `u q ticks` on A in increasing
(q,u) order is
`f25c6e2143cd330fe28a0654d9c758b288af210f8bdf015e32fd0c6ee30920bd`.
The digests use decimal integers, one space and a final LF per
line. The 51-row replay on Python 3.11.16 took 599.37 CPU seconds
with peak resident size 921927680 bytes. Python 3.15.3 recovered the
same ceilings. The check relies on the cited comparisons for the
terminal, late, sweep, middle and final sums.

## Pair ceilings for the replay

For q = 4,…,28 these are the affine ceilings ⌈W · Σ Yᶜ / D⌉ in
ticks **before** the spill. Columns are widths.

| q | 16 | 32 | 64 |
|---:|---:|---:|---:|
| 4 | 2967 | 125 | 2 |
| 5 | 51058 | 2402 | 22 |
| 6 | 551535 | 28989 | 258 |
| 7 | 3212286 | 246342 | 2170 |
| 8 | 3897056 | 1444635 | 12729 |
| 9 | 5064699 | 3047211 | 64359 |
| 10 | 7022851 | 2919533 | 269060 |
| 11 | 11768961 | 2816488 | 965926 |
| 12 | 18612618 | 5031196 | 2612666 |
| 13 | 28594227 | 7917636 | 3603951 |
| 14 | 43254278 | 10388030 | 1872417 |
| 15 | 60186537 | 14482458 | 798011 |
| 16 | 84648084 | 20427540 | 521547 |
| 17 | 105792250 | 24797455 | 790235 |
| 18 | 125578544 | 31502097 | 826465 |
| 19 | 145946976 | 38805614 | 1218044 |
| 20 | 160592153 | 45735612 | 1532298 |
| 21 | 169350537 | 53248078 | 1807124 |
| 22 | 164986658 | 57546385 | 2052805 |
| 23 | 119561937 | 46661788 | 1765689 |
| 24 | 109612373 | 47611078 | 2010571 |
| 25 | 87253211 | 42314120 | 1501595 |
| 26 | 68062300 | 36457016 | 1276600 |
| 27 | 59420111 | 35299189 | 1307753 |
| 28 | 49507255 | 31753215 | 940252 |

For q = 29,…,45 these are the original First ceilings ⌈W r⌉ in
ticks on A, **before** the common spill.

| q | 16 | 32 | 64 |
|---:|---:|---:|---:|
| 29 | 71296072 | 48267577 | 457870 |
| 30 | 46048650 | 34747815 | 329580 |
| 31 | 34103671 | 25633876 | 245390 |
| 32 | 21868271 | 19004307 | 177367 |
| 33 | 12701290 | 12320478 | 115712 |
| 34 | 8169012 | 8819786 | 83220 |
| 35 | 5349271 | 6436283 | 61467 |
| 36 | 3463107 | 4636727 | 44540 |
| 37 | 2281814 | 3409884 | 33260 |
| 38 | 1557250 | 2589798 | 25289 |
| 39 | 1173917 | 2171472 | 21464 |
| 40 | 940069 | 1927213 | 18948 |
| 41 | 826997 | 1899526 | 18775 |
| 42 | 890655 | 2320598 | 23012 |
| 43 | 517565 | 1433956 | 13595 |
| 44 | 262264 | 805112 | 7821 |
| 45 | 143241 | 489313 | 4893 |
