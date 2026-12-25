# The first active block needs a separate payment

**Paper result, unrefereed.** On days 4–7 the ordinary
abstract comparison can be too small even with no pin and
a constant continuation. Two additional payments suffice
for the free block. Both depend on the date at which the
off-center transition first becomes active.

## 1. A conditional example

Use width 64, q=5 and target start and turns zero. Require
all four days, with no forbidden day, and use exit value one.
Take one helper starting on center, staying through date
three and departing on day three. Give it passing earlier
ranks, for example by equality. The other four start off
center. These are positive [whole logs](Uniform2754WorkerThreeHistory.md)
through date four. All five are then off. Earlier days
are resolved by the first helper. The current rank words
are fresh and independent, including the target word.

The four remaining sites on date five are independently
uniform on [32,2048). No earlier observation restricts
their turns. Require one each at 1025, 1026 and 1024, with
the fourth outside these three sites. The first two supply
[Immediate](../../src/Alias29ContactsRepair.lean#L48-L55)
on day four. From 1025 take turn zero, visiting the sibling
on day five. From 1024 take turns 1,0,1. This helper enters,
stays with a passing rank on day six, then visits the
sibling on day seven. The rank comparison has probability
at least one half by symmetry. The 24 assignments are
disjoint. The physical probability R therefore satisfies

    R ≥ 24 (1−3/2016) / (32 · 2016³) > 9.13 · 10^−11.

Use the [ordinary abstract charge](Uniform2754WorkerThreeFreeBlock.md)
with cold fee 20/2048² and warm fee one quarter of it on
each day. The [off-center rate](../../src/Uniform2754HighSourceOrderedEventOrdBellmanTable.lean#L14-L14)
is zero on day four and positive on days five through seven.
The [exact replay](scripts/Uniform2754WorkerThreeOnset.py)
gives an abstract payment below 1.36 · 10^−11. It also
checks R exceeds 6.75 times that payment.

For the replay fix a target [second word](../../src/Alias29Alphabet.lean).
For each subset S of days compute the probability that
one abstract helper avoids hits there, using the two
center statuses and integer denominator 2048 per active
day. The first possible rank test is on day six. Average
over one helper's 255 words before taking the fifth power.
Apply the avoidance coefficients from Free block §5,
then average over the target word. This evaluates the
abstract law directly.

## 2. A replacement for the free block

Use the hypotheses on free histories and exit values in
[Free block §1](Uniform2754WorkerThreeFreeBlock.md). Replace
its date and rate assumptions by the following. Block entry
is at t=4. Fix the target and all ranks. Width is 16 · 2^k
with k=0,1,2. Use all four days, numbered locally 0,…,3.
Set

    h = 3−k,     K = 2048−2^(4+h),     β = q(q−1)/K².

Off-center hit and entry rates are zero before h, then
a=1/1024 and a/2 respectively. The abstract centered rule
is unchanged. Both fees vanish before h−1. From h−1 on
they are c=q(q−1)a²/4 and w=c/4.

Let A(P,s) be the abstract charge in Free block §1 with
the dates in P already paid, so J is their complement.
Apply the exit value to M+s. Optionally add the ordinary
extra two on the warm summands. The probability of
[Direct or Immediate](../../src/Alias29ContactsRepair.lean#L48-L55)
on every day weighted by v(N) is at most

    A(∅,0)
      + β   A({h−1,h},0)
      + β/2 A({h−1} ∪ {d : h<d≤3},1).

If h>1 and the entry center count is zero the two extra
terms can be omitted. In this case even the first required
day is impossible. The estimate uses the original q in
all three terms.

## 3. Accounting for the first pair

An owner initially centered follows the abstract centered
rule up to departure. One departing before the block
cannot furnish a distant site through date eight. Indeed,
after departure its absolute lifted distance starts at
one and grows by at most twice the previous distance plus
one. The other off-center owners started at a different
site from the target. Until local date h their sites and
the target have lifted range of length at most 1024.
There is no off-center direct hit or entry before h and
no pair of alternates for Immediate before h−1. For the
last assertion measure from the sibling at the following
date. See [History §2](Uniform2754WorkerThreeHistory.md).

First require direct resolution through h−1. Couple the
centered paths up to h, with all off-center owners silent
before h. Condition on these whole histories. The remaining
4−h days are fully active. Apply [Free block](Uniform2754WorkerThreeFreeBlock.md)
for three days, [Two days](Uniform2754WorkerThreeTwoDays.md)
for two, or §4 below for one. The base charge covers this
part because on the required initial hits all the early
factors equal one and the other summands are nonnegative.

The remaining case requires Immediate without Direct on
h−1. At date h only owners with a different start can
supply the two alternate sites. Each has K equally likely
positions, since the total lifted range has length 2048
and excluding the target start removes 2^(4+h) positions.
Earlier off-center logs impose no further restrictions.
The cost of an ordered pair is therefore at most 1/K².
Use the union bound over the at most q(q−1) choices.
The two selected owners are independent of all remaining
ones. For an upper bound drop the failure of Direct on
h−1 and still require all preceding days.

By [Free block §3](Uniform2754WorkerThreeFreeBlock.md)
the distance-1023 owner contributes nothing further.
On a repeat the distance-1024 owner may resolve h and
then stays off. On a change it can enter on h with
probability 1/2, in which case it cannot resolve h. If
it misses entry it remains off and silent. Charge the
repeat or missed entry by paying h. For entry on a change
require h from the remaining owners, give away every
later day and allow one extra center at exit.

In each case apply the same fully active comparison to
the remaining owners with just the indicated days required.
The histories tested by the ordered pair concern only the
removed owners. Reintroduce those two as independent
abstract off-center owners for a larger payment. They were
silent before h, and adding hits or exit count can only
increase the charge. The right side in §2 pays both cases
for every target pattern. This argument also permits
averaging over ranks after the comparison.

## 4. One active day

Here h=3, width 16. Fix the centered transitions on the
last day. For each other owner use an upper row with
disjoint categories of mass 1/1920 each for a direct hit
and the two alternate child parents. Also give mass a/2
to entry. All other mass is silent. The parent probabilities
are bounded by 1/1920 because the root range at date seven
has 1920 available positions, and each residue at date
eight has at most two of 3840. Entry requires one specified
turn. A prior departure leaves the owner too close for
these tests. The categories are disjoint by the same
distance calculation as in §3.

Couple the entry indicators to the abstract ones and
condition on them. If m of these owners did not enter,
put z=(1/1920)/(1−a/2) and p=a/(1−a/2). The union bound
for a direct hit or two distinct alternates is

    m z + m(m−1) z² ≤ 1−(1−p)^m.

The right side is the abstract probability of a hit among
them. The checker verifies all 29 inequalities for 0≤m≤28.
The exit counts agree under the coupling, so this also
works for any allowed continuation. A paid last day needs
only the entry coupling.

## 5. Reproduction and limits

From `docs/reduction`, run

```sh
python3 -IB scripts/Uniform2754WorkerThreeOnset.py
```

It prints the physical lower bound 671/7341411926016, the
exact abstract fraction and the last-day count 29. For
an integer matrix implementation set cold to one and warm
to zero on paid days. Apply each shift to the output
columns, clip to the exit cap and round every additional
weighted entry upward before summing.

This treats the unpinned prefix where all four days are
required. It leaves open a transition block with pinned
owners, an additional requirement at the exit site, and
any identification of the numerical ledger with a full
physical continuation.
