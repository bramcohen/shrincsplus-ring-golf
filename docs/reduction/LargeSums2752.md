# The six large-load inputs at 2,752 bytes

**Paper reduction and exact replay, conditional on the physical
comparisons below.** This specializes
[security_inputs_bands](../../src/Uniform2752SecurityInputsBands.lean)
and [hH1_of_inputs](../../src/Uniform2752HeavyBillParts.lean) on the
same draw. All six comparisons use the true probabilities on the
left. The script checks the arithmetic in ticks of 2⁻²⁰ µG.
No new Lean result is claimed.

## 1. A common choice of witnesses

Take q=i+1, i in range 98, k in Fin 3 and u=16·2^k. Draw q
independent uniform helper tickets a and one independent uniform
target ticket r. Write R for Event.regular k a r and Eⱼ for
deepAt j k q a r. Use

    Rp k q = prob q (fun a r => Event.regular k a r)
    A k q a r = True
    B₁, B₂, B₃, B₄ = constant empty sets at their respective types.

Then hR is equality. Every cardinal bound has zero left side and
nonnegative right side, and the cover premise has false antecedent.
These choices apply to all arguments, including loads outside the
priced range. No common exceptional event is subtracted from the
unrestricted sums.

Let W(k,q) = 2^20 · 10^6 · weightW k q. For each row sum over
the live width and load pairs indicated, multiplying the probability
column by W before summing. The bounds are

| Input | Width | Load | Probability | Upper ticks | Required ticks |
|---|---:|---:|---|---:|---:|
| h16 | 16 | 46–68 | Pr[R] | 1,199,707 | 1,199,707 |
| h32 | 32 | 46–72 | Pr[R] | 4,037,459 | 4,037,459 |
| h64 | 64 | 46–73 | Pr[R] | 47,150 | 47,150 |
| rest | all | 29–45 | Σ_{j=0…25} Pr[Eⱼ] | 388,974,387 | 390,189,042 |
| hm | all | 29–45 | Σ_{j=26…35} Pr[Eⱼ] | 9,278,169 | 9,286,386 |
| hf | all | 29–45 | Σ_{j=36…43} Pr[Eⱼ] | 114,961,936 | 114,961,936 |

In the first three rows the weighted sum is precisely
[sweepSum Rp k](../../src/Uniform2752LargeSweep.lean). In the next
two rows intersecting Eⱼ with A does nothing. The last row never
takes that intersection. The names and ceilings follow the two
Lean statements above.

## 2. Support and normalization

By [live and large_cut](../../src/Uniform2752LargeCut.lean), a
contribution needs 28 < q < [edgeCut k](../../src/Alias29ContactsWaveCases.lean).
The three strict cuts are 69,73,74. Thus q=29,…,45 accounts for
51 pairs, and q≥46 for 23+27+28=78 pairs. On each the same tick
multiplier is used by all three calculations. Expand it as

    W = 2^20 · 10^6 · npos k · pooled k q / 2^200 · unitCap k.

Use the entry at q in [bank](../../src/Alias29Pooled.lean) by
[common](../../src/Alias29Normalize.lean). The entry at 0 is not
the first load. In [Short2755](../../src/Short2755.lean) put
a=deep 1, b=deep 3, c=N 1, d=N 3. Then npos is 2^18 times
the coefficient of x^k in (a+(c−a)x)(b+(d−b)x).
[unitCap](../../src/Alias29HeavySum.lean) is the product of
[scale](../../src/Alias29Heavy.lean) = acc · 2^127 and
[rate](../../src/Alias29Distinct.lean) = slots k / [Zm](../../src/Windows93.lean).
In acc the division defining Q2 is natural division before
conversion to a rational. The replay expands these factors
independently and compares all 129 values with
[Early.weights](scripts/Uniform2754WorkerThreeEarly.py).
They are positive. This is also the weight passed to each history
in the last calculation. A price already using occurrenceCost
contains one unitCap, so only W/unitCap remains to multiply it by.

## 3. The regular event above the cut at 46

Use [DeepSweep §§2–5](DeepSweep.md) for the physical estimate
Pr[R] ≤ R⁺(u,q). It uses the positive sum over center runs, rank
words and guarded contacts, with the exceptional mass included.
Its witness for the regular probability is a majorant on these
pairs. Here Rp is the true probability. Termwise multiplication
by W and addition transport the estimate to this Rp.

For each of the eight exit intervals ending at 1,2,3,5,8,13,20,29
use the prices for that upper endpoint in both terms of the
difference. [The forward check](scripts/deep_sweep_forward.py)
compares each positive contraction with the directed endpoints.
After adding the exceptional term, write X for the exact positive
sum and t=⌈W R⁺⌉. The check gives t−1 < W X ≤ W R⁺ ≤ t on every
pair. Adding t by width gives the first three rows. The event R
is charged **once**, with no factor for the number of dates.
Every Eⱼ implies R and [union_le_regular](../../src/Uniform2752LargeSweep.lean)
works directly on their union.

## 4. Two unrestricted sums below 46

For q=29,…,45 the dates are disjoint by deepSum_ind in LargeCut.
Follow [DeepFull](Uniform2754WorkerThreeDeepFull.md) with the
permanent limits of [First §8](Uniform2754WorkerThreeEarlyFirst.md)
as an internal event T. This T need not equal A. Within each of
the first two date ranges the unrestricted charge is the sum on T
plus the probability of the union of that range on ¬T. Keep the
full exceptional price already included by early.low in the first
range. In the middle range the original middle_row pays only on T,
so we add the middle exceptional price below.

The two original sums of upward rounded products in
[Large](Uniform2754WorkerThreeLarge.md) are 390,492,639 and
9,286,386 ticks. At (u,q)=(32,29) split the old exit interval
(3,5] into (3,4] and (4,5]. Use the same price at both ends
of each interval, preserving the guard increments on middle
dates. Let x,y,z be the old and two new computed charges, already
weighted, before rounding the entire product for this pair. For
the remaining charge v within that product,

    ⌈v+y+z⌉ ≤ ⌈v+x⌉ − ⌊x−y−z⌋.

This replaces a term of the computed bound. It does not subtract
an upper estimate from a physical probability. Applying the lower
endpoint for x and upper endpoints for y,z from DeepFull §2 saves
at least 1,518,252 and 29,459 ticks respectively. This gives
388,974,387 for rest and 9,256,927 for the middle calculation on T.

For the middle exceptional charge use DeepFull §3. On the middle
union, 13 specified centers at a block boundary s=8,12,…,44
cost at most 2048⁻¹³ · q/512. At the first two boundaries the
necessary resolution at date 24 can be tested after the centers.
At the others test the early center at date 5,4,3 respectively
for u=16,32,64 before the specified centers. The fresh turns
bound the second test even for a reused label. This is one test
for the entire date range. Thus use the ceiling of the sum over
the 51 pairs of W times

    binom(q,34)/u^34 + binom(q,19)/(16u)^19
      + (q/512) · 10 binom(q,13)/2048^13 + 11 binom(q,15)/1024^15.

This adds 21,242 ticks and gives 9,278,169 for hm. The internal
spill charges occur in the bounds above even though A is true.

## 5. Last eight dates

Use [DeepFinal §§1–4](DeepFinal.md) on the actual width, load and
date. There are 51 · 8 = 408 triples. Stop at 40 for dates 36–39
and 44 for dates 40–43. Keep the joint prefix weights and their
loss at that same cutoff, including the extra state of weight twice
the prefix loss. The bound on its rate uses a maximum over center
counts, so it needs no monotonicity in that count.

At stop 40 the first eight outputs price sizes 3,…,10. Apply the
separate upper bound to the remaining sizes as label 11. At stop
44 use the sum over sizes 3,…,q and group by min(size,11) before
rounding. Only the sum bounds the physical charge at that date.
There is no claim of a separate bound on each physical class at
stop 44. The nine ceilings per triple give 3,672 outputs. Adding
the guard outputs gives 114,961,731 ticks, and the separate
stop-40 label contributes 205 more. Thus hf costs 114,961,936
ticks, including the loss. There is no additional exceptional
event restriction on these dates.

## 6. Consequence for the heavy bill

The six bounds depend on these physical comparisons. For the sweep they
include the schedule and contact comparison through the terminal
column in DeepSweep. For the early and middle bounds they
include the first-marker selection and exit schedule in First,
the added guard terms of Large, and the exceptional-event argument
in DeepFull. For the last eight dates they include the history
inequality, the interpretation of the path and terminal tables
and the prefix loss bound of DeepFinal. The replay checks finite
arithmetic under these inputs. It does not supply Lean terms for
the six inequalities or close the other fields of security_inputs_bands.

Use the six required ceilings of §1 directly in hH1_of_inputs.
The three width rows pay 5,284,316. Its generic treatment of the
cover reserves 303,597 ticks, giving an early ceiling of
390,189,042 + 303,597 = 390,492,639. Hence large_note gives
520,025,277 ticks for the deep charge and hH1_of_inputs applies.

There is a stronger bound available from
[large_rows](../../src/Uniform2752LargeCut.lean) without changing
any physical estimate. With A true the outer term Pr[¬A] vanishes.
Take the four row bounds to be 5,284,316, 388,974,387, 9,278,169
and 114,961,936. Their sum is **518,498,808 ticks**, saving
1,526,469 ticks relative to large_note. By coreSplit and both_le
as in hH1_of_rows this gives

    10^6 · largeBill coreHeavy
       ≤ 109 · 4002/4379 + 518498808/2^20
       ≤ 594.094891 ≤ 713.58.

This is an optional tighter estimate. The six inputs of
security_inputs_bands retain their original ceilings.

## 7. Replay and scope

Run from the repository root with Python 3.11 or later.

```sh
python3 -IB docs/reduction/scripts/LargeSums2752.py
python3 -IB docs/reduction/scripts/LargeSums2752.py --full
```

The [script](scripts/LargeSums2752.py) reads the six ceilings in
both Lean statements, compares the support and exact weights,
recomputes the replacement savings from the published intervals
and the middle spill from its probabilities, and adds the eight
guard rows. Both modes run the [terminal and path table checks](scripts/deep_final_tables.py).
The first command uses the published sweep, baseline, bracket
and final tables. The second also regenerates all 78 sweep prices
with deep_sweep_forward, the original 51 early and middle products
and split comparisons with [DeepFull --full](scripts/Uniform2754WorkerThreeDeepFull.py),
and the joint prefix and final transcript with
[deep_final](scripts/deep_final.py). The latter uses a C++17
compiler with 128-bit integers and Boost.Multiprecision headers.

For separate successful runs of the three long calculations, save
their full stdout in order from deep_sweep_forward.py,
Uniform2754WorkerThreeDeepFull.py --full and deep_final.py. Use

```sh
python3 -IB docs/reduction/scripts/LargeSums2752.py --logs sweep.log baseline.log final.log
```

This checks the reported totals and load coverage against the
same tables. A transcript check assumes the supplying programs
completed with assertions enabled.
