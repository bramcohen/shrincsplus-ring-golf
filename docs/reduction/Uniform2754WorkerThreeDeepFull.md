# The two unrestricted deep sums at 2,752 bytes

**Both sums fit with the trivial cover.** This is a conditional paper
bound for `rest` and `hm` in
[`top2752'`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Uniform2752TopInputsComposed.lean#L81-L102).
It uses the ticket law, schedule bounds and directed arithmetic of
[First](Uniform2754WorkerThreeEarlyFirst.md) and
[Large](Uniform2754WorkerThreeLarge.md). The [companion calculation](scripts/Uniform2754WorkerThreeDeepFull.py)
uses rational and integer arithmetic. The physical inequalities and
their numerical realization still need Lean proofs.

| First date | Sum in ticks of 2⁻²⁰ µG | Cap | Room |
|---|---:|---:|---:|
| 0 through 25, `rest` | 388,974,387 | 390,189,042 | 1,214,655 |
| 26 through 35, `hm` | 9,278,169 | 9,286,386 | 8,217 |

## 1. What changes when the cover is trivial

Use the 51 pairs of widths u = 16, 32, 64 and loads q = 29,…,45,
with W(u,q) the positive tick weight in [Large §1](Uniform2754WorkerThreeLarge.md#1-the-cut-and-the-probability-space).
Write Eⱼ for `deepAt j`. Let T be the permanent limits of
[First §8](Uniform2754WorkerThreeEarlyFirst.md#8-positive-word-calculation-and-rounding)
on the actual draw, including the compulsory arrival when present.
Keep T as an internal partition even when the theorem takes `A := True`.

The earlier calculation gives 390,492,639 ticks for the early
events on T plus **all** of Tᶜ. It gives 9,286,386 ticks for the
middle events on T alone. The first number exceeds the new early
cap and the second leaves the middle part of Tᶜ out. Simply taking
empty exceptional sets in [the composition](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Uniform2752HeavyBillParts.lean#L75-L114)
proves neither numerical premise.

For each of these two ranges R we must bound

    Σ_(u,q) W(u,q) Σ_(j∈R) Pr[Eⱼ].

The Eⱼ are disjoint by [`First` and `firstUnique`](../../src/Alias29ContactsRepair.lean#L135-L160).
Thus an exception is paid at most once within each range. In the
early calculation keep its full original price. In the middle
calculation add the restricted price of §3 below. To make room
for both we refine a single pair.

## 2. Split one of the exit ranges

Take **u = 32 and q = 29 only**. In the first nine blocks let
M be the maximum number of run exits in one block, counting
c + m + b − h as in First §8. A separate compulsory non-arrival
is already paid in First §7. There is no width shift at 32. Replace 3 < M ≤ 5 by 3 < M ≤ 4 and 4 < M ≤ 5.
Keep all other brackets and all permanent limits fixed.

[First §7](Uniform2754WorkerThreeEarlyFirst.md#7-the-forward-prices)
uses the exit parameter e as an upper bound on the number of
exits in each of those blocks. The ordinary excess at lag ten
is at most e and the guard allowance is 3e. This applies at e = 4
too. Keep the extra guard increments of [Large §3](Uniform2754WorkerThreeLarge.md#3-first-markers-supplying-the-guard)
on the middle dates. Recompute the site prices, the first sieve,
the donor vectors, the flags' prices and the guard at the upper
endpoint of **each** bracket.

For a bracket (a,b] the calculation of First Lemma 10 takes the
upper rounded value for M ≤ b and subtracts the lower rounded
value for M ≤ a, **both at the b prices**. This bounds precisely
the contribution first admitted there. Nothing requires that
optimal prices for different endpoints be monotone. In particular
the lower term of (4,5] still uses the 5 prices.

Here are outward intervals for the weighted backward charges.
Each includes both branches, with 22 triple and 26 other dates
in the early part and ten of each in the middle part. The
triple branch starts at date 4 in the early part by the
unsupported prefix through date 5.

| Exit range | Early ticks | Middle ticks |
|---|---:|---:|
| (3,5] | [4,852,425.043877, 4,852,425.043878] | [106,434.115835, 106,434.115836] |
| (3,4] | [2,676,529.055881, 2,676,529.055882] | [62,654.442014, 62,654.442015] |
| (4,5] | [657,643.661255, 657,643.661256] | [14,320.388607, 14,320.388608] |

This is a replacement **inside the evaluated upper bound**.
Write x for the old computed bracket and y for the sum of its
two replacements in the same units. If z is the rest of the
pair's computed charge, including any spill charged there, then

    ⌈z+y⌉ ≤ ⌈z+x⌉ − ⌊x−y⌋.

The table gives gains of at least 1,518,252 and 29,459 ticks.
No lower bound on any physical event was subtracted. This
already gives the claimed early sum and leaves a middle
charge on T of 9,256,927 ticks.

## 3. The middle part of the exceptional draws

Fix a target ticket and use the independent helper tickets of
[Sites §1](Uniform2754WorkerThreeEarlySites.md#1-independent-inputs-and-the-target).
On `deepAt j` we have `regular`. Each turn t < j then requires
a resolving center, D at t or O at t+1 by Sites Claim 1. For a necessary
condition drop the rank and direction test on the center.

Consider the event that **13 specified labels** are centers
at a fixed s in 8,12,…,44. Intersect it with the existence of
a first date in 26,…,35. Its probability is at most

    2048⁻¹³ · q/512.                                              (1)

Indeed a helper at date s is uniform before reduction on an
interval of length u·2^s. With d more independent turns from
any given site the new interval has length 2^d. For either
length L divisible by 2048 each residue modulo 2049 has mass
at most ⌈L/2049⌉/L ≤ 1/2048.

* **s = 8 or 12.** Impose the 13 centers at cost at most
  2048⁻¹³. Given the helpers through s, use the necessary
  condition at t = 24. Each label has at least 12 fresh turns
  to either of the two sites at 24 and one more to O at 25.
  The union bound costs at most 3q/2048 ≤ q/512. This also
  applies to the 13 specified labels.
* **s ≥ 16.** Use t = 5, 4, 3 at widths 16, 32, 64 respectively.
  The helpers and target lie in [0,512) at t. Both D at t and
  O at t+1 are outside the possible intervals by Sites §3.
  In detail, for target position x and bit b, D is
  x+1024+(1−b), and O is 2x+b+1024+(2 if b=0 else −1).
  They lie in [512,2049) and [1024,2049) respectively.
  Some helper must therefore be a center at t, at cost at
  most q/512. Expose all prefixes through t. Every specified
  label still has at least eleven fresh turns before s,
  even the label witnessing this earlier center. This gives
  the remaining factor 2048⁻¹³.

The only conditioning is on the target and the stated prefixes.
In particular we never assume independence between two positions
of the same label. The witness at 24 or t is common to the
entire middle range.

Sum (1) over ten boundaries and all choices of 13 labels.
Keep the other three estimates of First §8 unchanged. The price
for one pair before weighting is at most

    binom(q,34)/u^34 + binom(q,19)/(16u)^19
      + (q/512) · 10 binom(q,13)/2048^13 + 11 binom(q,15)/1024^15.

Multiply by W and sum before taking the ceiling to get 21,242
ticks. Adding this to 9,256,927 gives 9,278,169. This proves
both displayed bounds under the cited paper hypotheses. Neither
the sweep nor the last eight dates use this refinement.

## 4. Replay

From the repository root, with assertions enabled, run

```sh
python3.11 -IB docs/reduction/scripts/Uniform2754WorkerThreeDeepFull.py
python3.11 -IB docs/reduction/scripts/Uniform2754WorkerThreeDeepFull.py --full
```

The first command checks the contact bounds and the 51 spill
terms. For the 204 changed or replaced cases it compares the
backward calculation with the positive forward contraction in
[EarlyCheck](scripts/Uniform2754WorkerThreeEarlyCheck.py).
The latter tracks a crossing of the previous limit. Both
directions share the site prices and guard inputs. Each of the
six aggregate differences is below 10⁻¹² tick. The two integers
printed after each case count enclose the backward amount in
millionths of a tick. The second command also reconstructs both
original totals from the 51 pairs. These checks cover arithmetic.
They leave the physical schedule argument to First and Large.
