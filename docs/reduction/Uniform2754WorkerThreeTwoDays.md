# Two consecutive days with free helpers

**Paper result, unrefereed.** The abstract transition in
[BellmanTable.Rows](../../src/Uniform2754HighSourceOrderedEventOrdBellmanTable.lean)
14–34 pays for two consecutive days of Direct or Immediate
with the ordinary cold fee and the sum of the two single-day
warm fees. The proof takes the two days together. It allows
every nonnegative increasing function of the exit count.
It does not require the two exceptional events to be independent.

## 1. Statement

Fix the target path and all rank comparisons. There are q≤29
independent free helpers. At date t≤44 condition each one on
a positive whole [history](Uniform2754WorkerThreeHistory.md)
through t, with no site pin or pending test. Both days use
the ordinary positive rate, so width · 2^t > 1024. Take
any required subset J of the two days. There is no forbidden
day. Let N be the number on center at t+2 and let v be
nonnegative and nondecreasing. Count clipping and any fixed
extra count can be included in v.

The load range includes the unpadded bucket in
[swappedFee](../../src/Uniform2754ChainThreeFold.lean#L30-L32),
where i belongs to Fin 25 and the bucket size is i.val+4.
This gives q≤28. The extra case q=29 covers one more
**free** owner. A [launch](../../src/Uniform2754ChainThreeLaunch.lean#L154-L174)
also adds an owner, but its carrier law and the
[suffix tests](../../src/Uniform2754HighSourceTriple.lean#L12-L13)
still require a separate comparison.

Write a=1/1024, c=q(q−1)a²/4, w=c/4. Use this independent
transition per helper for the comparison.

* Off center, it resolves and stays off with probability a,
  enters without resolving with probability a/2, and otherwise
  stays off without resolving.
* On center, it leaves and resolves with probability 1/2.
  Otherwise it stays and resolves exactly when the rank passes.

Let M be the exit count in this process and let Z_d be one
if any helper resolves day d, and c otherwise. Then

    E[1{each d in J has Direct or Immediate} v(N)]
      ≤ E[(∏_{d in J} Z_d + w Σ_{d in J} ∏_{i in J except d} Z_i) v(M)].

The right side keeps the ordinary exit value even for a warm
term. Replacing it by v(M+2) in that term is safe by monotonicity,
as is rounding either fee upward. All products are inside the
expectation. The result uses the abstract transition directly.
[Same cell](Uniform2754WorkerThreeSameCell.md) explains why an
intermediate comparison on the original physical history needs care.

## 2. Three profiles for off-center owners

Follow [History §2](Uniform2754WorkerThreeHistory.md) through
the last observation. In the free case let N₀ be the entry
denominator there, with h effective bits, and e the earliest
possible alternate. At dates t,t+1,t+2 an upper bound for
each specified alternate site is

    r_i = [h+i≥e] H(h+i) / (2^i N₀)      (i=0,1,2).

Here use zero directly when the event is impossible. The
denominator always refers to the same entry history. At t
use the two alternate parents of the target children. At
t+1 use those two parents and the alternates required for
Immediate at t. At t+2 use the alternates for Immediate
at t+1. The distance argument in History applies to all of
them. For example, at i=2 measure from the sibling on the
second day. The last step differs from that sibling by at
most twice the previous distance plus one, before reduction.

In units of 1/8192 the following three profiles suffice.

| Profile | x at t | y at t+1 | z at t+2 |
|---|---:|---:|---:|
| A | 8 | 4 | 4 |
| B | 0 | 8 | 4 |
| C | 0 | 0 | 8 |

With an earlier observation and h=10,9,8 respectively use
A,B,C. All other cases satisfy r_i≤5a/9 by the integer
sweep. Mix A,B,C with probabilities 5/9,5/18,5/36 and
a silent row with probability 1/36. This gives exactly
5a/9 in each coordinate. A silent row can be replaced
by C for an upper bound. The mixture applies to a whole
owner, once, before multiplying different owners' rows.
Its validity follows from the disjoint categories below.

## 3. A positive row retaining the next-day dependence

Use local dates 0 and 1. A bit D_i grants a direct hit.
Bits C_i and H_i indicate the distance-1023 and distance-1024
alternate parents for day i. By [History §4](Uniform2754WorkerThreeHistory.md)
the condition for accepting day i is covered by

    D_i anywhere, or both C_i and H_i somewhere.

Indeed, if Immediate holds without Direct, no helper visits
the sibling. Each of its two children then requires the
other parent. These are precisely the two alternate sites.
The converse implication for the upper row is unnecessary.
For example a send on a failing rank can still receive D_i.
Combine helpers by bitwise union and add their exit counts.

On one owner the following is an upper row. Masses are in
8192nds. An entry followed by a stay keeps the actual rank
test. All other listed direct hits are granted in full.

| Source | Bits | Exit | Mass |
|---|---|---:|---:|
| First off-center sibling parent | D₀ | 0 | x |
| Enter on 0, leave on 1 | D₁ | 0 | x/4 |
| Enter on 0, stay on 1 | D₁ if rank passes | 1 | x/4 |
| First exceptional pair, distance 1023 | C₀ | 0 | y |
| Second off-center sibling parent | D₁ and, if the missing bit repeats, H₀ | 0 | y |
| Enter on 1 | H₀ if the missing bit changes | 1 | y/2 |
| Miss that entry, only when the bit changes | H₀ | 0 | y/2 |
| Second exceptional pair, distance 1023 | C₁ | 0 | z |
| Second exceptional pair, distance 1024 | H₁ | 0 | z |

Give the rest no bits and exit zero. To justify the fair
turns, fix any prefix ending at a named site at date s≥t
before the turn at s. The log through t and the site depend
only on the start, fixed ranks and turns strictly before s.
Of the equally weighted completions, half take each turn
at s. Apply the same argument to the longer prefix after
entry for the next turn. Summing over the allowed prefixes
gives y/2 and x/4 in the table. This step uses the absence
of a pin or other test of those future turns.

The first off-center
sibling parent can only visit or send and end close to the
target, off center. The other first parent can enter on
one turn, after which the next turn is still fair. Missing
that entry leaves a nearby off-center site. None of these
paths can be a later alternate in this interval. At t+1
the two ordinary alternate parents are distinct from C₀.
Exactly one of them equals H₀, selected by whether the
missing bit repeats. Their children and those of C₀ are
nearby, so they cannot supply C₁ or H₁. Only the stated
entry can end on center from these three sites. These
facts follow by applying step(x,b)=2x+b modulo 2049 to
the offsets in History §4.

Thus the table accounts for each contributing trajectory in
one category. Increasing a category to its bound moves mass
from a zero outcome. All table entries are linear in x,y,z
and the total is at most 8192 for each profile. This proves
the mixture claim in §2 and preserves the joint occurrence
of H₀ with the next hit or entry.

The [trajectory audit](scripts/Uniform2754WorkerThreeCoverage.py)
computes the parent sets directly from both children of
each of the 2049 sites. With the target translated to zero,
it checks every off-center start, both target and helper
turns and both rank bits. On each of the 131,072 such paths the
assigned category contains all physical hits and alternate
bits and has exactly the physical exit status. The 64
centered starts and turn/rank combinations check the common
trajectory through departure in §4. For each of the eight
day and target choices, the audit enumerates all 16 possible
occupancies of the three parent sites and values of the
qualified-send flag. These four bits suffice for any number
of helpers. It checks the covering condition with actual hits
before granting any extra hits.

## 4. Removing shared outcomes and checking all exit values

First condition on the paths of helpers already on center.
Use the same turns in the two experiments until departure.
A departed helper cannot return or supply another alternate
in the remaining day. Ignore any later abstract gains for
a lower bound. Remove the days already supplied from J
and include their common exit contribution in v.

In profile A the event of entering on 0 and staying on 1
has mass 2/8192 in both the upper row and the abstract row.
Couple that category exactly, including its rank test.
Condition on the set of owners taking it and remove them
the same way. All other A rows now have total 8190 in the
physical units. For B and C the physical row has no such
event. In their abstract rows keep the exit count on that
event but ignore its possible rank hit. This only lowers
the right side. No rank parameters remain. The remaining
rows are independent conditional on the specified set.

The audit also builds both full tables for every target
turn pattern, profile and second rank bit. It tags entry
followed by a stay, so a different event with the same
output retains its mass. Removing the tagged event in A
or lowering its rank bit in B and C gives precisely the
two tables used by the threshold checker. The audit uses
the probability bounds of §2 and the fair turns of §3.

Let n be the number of remaining owners. Lower the fees on
the right to n(n−1)a²/4 and a quarter of that, dropping
warm summands for days already supplied. The abstract row
has denominator 2048² before conditioning. After removing
the shared event for A, the ratio of its remaining mass
to that of the corresponding physical row is still 512
in the two integer scales. Thus the product comparison
can use integers with a factor 512^n. Represent both fees
in units of 2^−24. A two-day payment has denominator at
most 2^48, including the terms with just one warm fee.

For each of the 4,495 triples of remaining profile counts
with sum n≤28, convolve both rows. For each of four required
subsets and each threshold 0≤k≤n sum the payments with
exit count at least k. The [checker](scripts/Uniform2754WorkerThreeTwoDays.py)
finds a nonnegative difference for each of the 395,560
comparisons for each choice of repeat or change. For q=29
the only new cases after removing shared outcomes are
the 465 triples of sum 29. Each gives 4 · 30 thresholds,
another 55,800 comparisons per choice. All pass. Every
nonnegative increasing v on these counts is a nonnegative
linear combination of threshold indicators. Averaging over
the shared outcomes and profile mixtures proves §1.

## 5. Reproduction and limits

Run from `docs/reduction` with Python 3.11 or later.

```sh
python3 -IB scripts/Uniform2754WorkerThreeCoverage.py
python3 -IB scripts/Uniform2754WorkerThreeTwoDays.py
python3 -IB scripts/Uniform2754WorkerThreeTwoDays.py --extra-owner
```

The first script reports 131072 off-center and 64 centered
trajectories, 128 implication checks and 24 coupled tables.
The second prints `repeat 395560` and `change 395560`.
The third prints `repeat 55800` and `change 55800`.
The argument can be averaged over whole histories and rank
patterns. Two successive applications do not automatically
give a four-day comparison. A witness on the last day can
specify a site at the next boundary, where an induction
hypothesis indexed solely by the center count may no longer
apply. Pinned owners, forbidden days and deeper Joined tests
are outside this result.
