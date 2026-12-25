# What an off-center helper can supply after its cut

**Paper result, unrefereed.** This note treats the off-center
branch of [Release](Uniform2754WorkerThreeRelease.md).
It bounds the contributions of a newly prescribed helper
to Direct and Immediate within a prefix block. It also
gives the extra fees needed for a positive sum over pairs.
The bounds are local to the specified histories.

## 1. Cut and dates

Use the completion experiment of Release §1 for a first
site at T=j+1+i. Its cut is r=T−11=j−10+i. The factor
1/2048 has already been taken outside the integral.
The helper has ordinary free turns strictly before r.
At r it must use the unique eleven-bit completion, if
one exists. A failure of completion has zero weight.
This is before division by any pin probability.

Take a four-day block starting at a with a+4<j, so
even its last day is strictly before j−1. Use a first
cut in the block. The following claims concern a helper
off center at r. Use C_t and H_t as in
[Carry §1](Uniform2754WorkerThreeCarry.md), the two
alternate sites at date t+1 that can supply Immediate
on t in the absence of a visit to the sibling. Their
distances from the continuing center are 1023 and 1024.

* A visit or qualified send on r is covered by granting
  either turn from the off-center sibling parent. No
  entry is possible on r. The helper is off center at
  every date from r+1 through j.
* Of C_r and H_r exactly one can reach the pin. H_r
  requires a repeat of the target turn. A helper at H_r
  can be granted a hit on r+1 and stays off center.
* On r+1 a direct hit can only be a send from the
  off-center sibling parent. We may grant the send
  regardless of rank. A repeat makes this parent H_r.
* A pair on r+1 can use this helper only at C_{r+1}.
  This requires a repeat on the interior days considered
  here. On later days t<j the helper supplies neither
  a direct hit nor a pair.

To check the claims translate the center at r to zero.
Write p for the 11−i target bits through day j, most
significant bit first. Let u be its first bit, and M
the residue in [Release §2](Uniform2754WorkerThreeRelease.md).
A site y at date r+d is feasible exactly when

    (M − 2^(11−d) y) mod 2049 < 2^(11−d).

The residue itself gives the remaining turn word. The
center u at r+1 fails this test. Any later center through
j would give a path from u by following the target first,
so that is impossible too. At r+1 test 1026−2u and 1025
for C_r and H_r. At any date with center z and target
bit b the off-center sibling parent is z+1025−b and the
other parent of the continuing child is z+1024+b.
The alternate sites one date later are 2z+1026−2b and
2z+1025. All expressions are modulo 2049.

The [check](scripts/Uniform2754WorkerThreeCut.py)
tests all 24,572 triples (i,p,x) with 0≤i≤9 and
0≤x≤2^i. For the 22,520 with r<j−1 it finds 11,242
feasible H_r and 11,278 feasible C_r. In 124,936
subsequent day tests before j it finds 22,484 possible
off-center sends and 11,224 possible later C sites,
all on r+1. The check includes the change at r+1=j−1
when i=8, which is outside the block under consideration.

## 2. Costs on clean histories

Fix the target path. At a take an ordinary off-center
[whole log](Uniform2754WorkerThreeHistory.md), before
selecting any witnesses in this block. Use the clean
histories of [Free block §2](Uniform2754WorkerThreeFreeBlock.md)
with earliest possible distant site at age 10 or 11.
In particular there is no previous disclosed cold site.
Let p_d be the specified-site bound there for date a+d,
in probability units, and put A=1/1024. Thus p_d≤A.
The denominator in every p_d is fixed at block entry.

For any particular site after k prescribed turns,
the bound is 2^k p_d, by [Reset §3](Uniform2754WorkerThreeReset.md).
These costs therefore suffice.

| Event | Date of observation | Bound |
|---|---|---:|
| Direct grant on r | r | p_{r−a} |
| A specified C_r or H_r | r+1 | 2 p_{r+1−a} |
| Direct grant on r+1 | r+1 | 2 p_{r+1−a} |
| C_{r+1} | r+2 | 4 p_{r+2−a} |

Use a row only when the corresponding day is in the
block. The second and third rows can be the same event.
Multiplying their bounds would be incorrect.

### A grant for a helper outside the chosen pairs

Suppose a term of a positive sum has chosen its pair
owners. An owner outside those choices needs only its
direct grants and centered exit. No failures at the
alternate sites have been tested. For d=r+1−a in
{1,2,3}, set

    s = 1 − Σ_{i<d} 3 p_i / 2.

This lower bounds the mass with no earlier direct grant
and no earlier entry. At a first contribution the
off-center parent costs p_i and an entry costs p_i/2
with its fair turn. At the cut entry is impossible.
Earlier visits and entries leave the helper too close
to supply the sibling parent on r+1. A direct grant
on r+1 has no further contribution within this block.
The short-path check starts at the center or the other
parent of the sibling. For each gap from one to three it
tries all target and helper bits through the later date
and both choices of the next target bit. None of the
336 cases reaches a distant site, and no path from the
off-center parent reaches the center. This includes an
entry by starting at the center just after that entry.

One may therefore replace that last grant by a coin of
probability 2A, independent of the other direct grants
and entries. Indeed, first erase it. Its mass is now
in the silent outcome. The coin on the silent outcome
alone restores enough mass because

    2 p_d ≤ 2 A s.

On the other outcomes the coin can only increase the
payment. The check tests 516 rate cases. At the three
peaks above 5A/9, p_d=A and s=1. In all other cases
s≥1−9A/2>5/9. If a genuine early entry is shared with
another process, the same comparison works before
normalization on the complement. The silent mass used
above excludes every such entry.

This replacement is for pricing that term with
nonnegative increasing hit and exit payments. It is
not the conditional probability of a send after an
arbitrary site observation.

## 3. Pair owners

Keep positive pair tests at given dates. Within four
days the pairs use disjoint owners by
[History §4](Uniform2754WorkerThreeHistory.md).
The next two cases are priced differently.

### One cut on the day of the pair

Take an unordered pair of labels h,g. Suppose h has
r=t and g is free through the site at t+1. Reaching
either named site rules out earlier hits and entries
in the block by [History §4](Uniform2754WorkerThreeHistory.md).
Write p_h,p_g for
their respective specified-site bounds at t+1 on the
original entry histories. Only one choice of C_t,H_t
for h is feasible. Its mass with the other label is at
most 2 p_h p_g by §2 and independence. This equals the
sum of the two ordinary upper masses p_h p_g for the
two orders.

This equality of mass extends to the following grant
rule when the current helper words are independent and
identically distributed, unobserved, and independent
of these site tests. On a repeat grant the H owner
the hit on t+1. Neither owner enters. On a change
only g can be H. Grant that helper entry on t+1 on
one fair turn, with the ordinary centered path from
then on. This covers the case when it stays free and
the experiment R of [Entrants §1](Uniform2754WorkerThreeEntrants.md)
when a later cut on center is relaxed. At a cut on
t+1 itself, entry is impossible and the same grant
still suffices. C supplies nothing further.

For either orientation in the ordinary upper rows the
averaged future hit mask and exit count of the pair
are the same. In the change case exchange the two
unobserved helper words and use the same fair centered
turns. The target word stays fixed. At the last day
a common count shift for a chosen pair is also invariant
under the exchange. This argument requires a payoff
that does not distinguish the two labels after the
exchange. It gives no such identification for individually
fixed, unequal rank patterns or for later tests of
their prescribed sites.

### Two cuts and the preceding cut

At an interior t let s be the number of heads with
cut t−1 and u the number with cut t. Suppose q≥4 slots
are available, with m≤q heads in total. Every other
candidate must be silent or have site bound at most A.
Assume the heads have the first pin geometry of §1
and owner histories are independent. Take at most
one head of age zero. This condition follows for a
[complete trail](../../src/Alias29CoverComplete.lean#L9-L17)
of length at least three. The two possible age-zero
[intervals](../../src/Alias29CoverBits.lean#L10-L11)
are the two halves. They would have to be first and
last. With an intervening tile the
[trail rule](../../src/Alias29CoverTrail.lean#L19-L22)
requires the last left endpoint to exceed the end of
the first half, which it does not.

A head with cut t−1 can supply only C_t. For its H_t
partner there are at most u candidates costing 2A and
q−s−u costing A. The C_t head costs at most 4A.
For two heads both cut on t, partition the u heads by
which site is feasible. There are at most ⌊u²/4⌋
opposite pairs, each costing at most 4A². Every pair
in these two groups requires a repeat. Pay for t and
t+1 and remove both owners, which stay off center.
If t is the final day, record the t+1 grant across
the boundary.

The total of these costs is at most

    A² [s (8u + 4(q−s−u)) + 4⌊u²/4⌋].

It vanishes at t=j−10. For t≥j−9 take b=m, except
b=1 at t=j−9 with m=3. Then the bracket is at most
8b(q−1), so the total fits b(q−1)/(255·511).

For b=m use s+u≤m. When s≥1 the first term is at most
8s(q−1), and the second is at most 8u(q−1). For b=1
in the exceptional case, s≤1 by the age-zero condition.
If s=0 the bracket is at most eight. If s=1 then u≤2,
so the bracket is at most 4(q−1)+8+4≤8(q−1). The last
inequality needs q≥4. The integer check verifies 81,640
label-count cases through q=29. Equality in the bracket
bound occurs only at q=4, m=3, s=1, u=2 in the exceptional
case. The comparison keeps the original load even if
some labels have already been removed.

This spends **one** β of [Turn §1](Uniform2754WorkerThreeTurn.md).
In the completion experiment the two families above
share it. The lag-ten estimate in Turn is replaced here
by their combined bound. Adding the two estimates would
charge some pairs twice. The single-cut case in the
preceding subsection uses the ordinary pair comparison.

## 4. Paying direct grants without deleting pair choices

For a fixed choice of pair owners, each remaining
prescribed owner has at most one extra direct grant
in §2. Use independent coins on those labels. They
are independent across days. One may increase the
probability of a grant on day t to λ_t=2A times the
number of heads with cut t−1, irrespective of which
labels were selected. The number is at most b in §3.
At q≤29 we have λ_t≤29/512 and

    1/(1−λ_t) ≤ 17/16.

For each required day a term either names a pair or
requires a direct grant. Artificial coins on pair days
are unused. Require all those unused coins to fail
and multiply by the reciprocal of their joint failure
probability. This leaves the term unchanged. Thus one
can first draw a common set of paid days using these
coins, then sum over direct grants and pairs on the
remaining days, allowing factor 17/16 for each chosen
pair. This identity concerns the order of summation.
It does not test any unselected physical site.

If the resulting weighted pair comparison holds for
every remaining mask, averaging the ordinary abstract
payments raises a cold fee c_t to

    λ_t + (1−λ_t)c_t ≤ c_t + 2A b

when 0≤c_t≤1. A single warm summand on t is multiplied
by 1−λ_t, so its original coefficient is sufficient.
The increase 2A b fits the direct allowance
3Am/2 + b(1/511−3A/2). The check tests the coin
identity on all 256 configurations of absent, pair,
supplied and missing days for each of four rate lists.

## 5. Where the trial pays these amounts

The following specifies the numerical row on a fully
active interior day. Write h for the largest marker age,
m for the number of distinct heads and R(x)=⌈2³⁰x⌉.
Use j−9≤t≤min(j−2,j+h−9), with u·2^t>1024 at width u.
Set b=1 if t=j−9 and m=3, and b=m otherwise. Define

    c = q(q−1)/2048²
    X = R(3Am/2) + R(b(1/511−3A/2))
    F = R(m(q−m)/(511·2048))
    G = R(m(m−1)/(2·511²))
    B = R(b(q−1)/(255·511)).

In units of 2⁻³⁰ the trial uses

    cold on t             R(c) + X + F + G + B
    warm on t             R(c/4) + ⌈F/4⌉
    pay t and t+1         B.

The direct allowance is X in the **cold** coefficient.
The transition row adds its first summand from j−10
onward. The lag-ten correction adds its second summand
from j−9. At j−10 no earlier head can require the coin.
The repeated-turn version keeps the added B in cold,
removes B from warm and puts it on the separate
two-day payment, carrying the next grant if necessary.
Only that separate B is used for §3. Only X is needed
for the increase of §4. No part of F, G or the extra
cold B is needed for either argument.

The [calculation](scripts/Uniform2754WorkerThreeCut.py)
checks 858 fee rows for 4≤q≤29, 1≤m≤q and both choices
of date class. The largest cold, warm and separate
numerators are 69504848, 105834 and 6691059 respectively.
Even the intermediate warm plus B stays below 2³⁰.
This identifies the fee inputs only. It does not show
that a computed matrix bounds its physical counterpart.

## 6. Reproduction and limits

Run from `docs/reduction` with Python 3.11 or later.

```sh
python3 -IB scripts/Uniform2754WorkerThreeCut.py
```

This checks geometry, specified-site arithmetic,
label counts and the coin identity. Applying these
bounds to an entire block also needs the weighted
comparison in §4 and a continuation argument on the
actual histories. This note excludes previously
disclosed sites, incoming tests, the day just before
the forbidden day and the forbidden block itself.
