# Which marker bounds survive conditioning on the history?

**Paper argument, unrefereed.** The next table bounds two
one-owner events. A separate four-day argument below gives a
joint bound when several days require two distinct owners.
A direct resolution on the next day can still depend on the
same owner. Section 5 gives an example in which it is certain
that a marked owner can send.

| Earliest site pin after day t | Off-center parent at t | Specified alternate child parent at t+1 |
|---|---:|---:|
| 10 days | 1/511 | 1/255 |
| 11 or more days | 1/1023 | 1/511 |
| No pin | 1/1024 | 1/1024 |

The first column of bounds also applies to an off-center
rank-qualified send. The second refers to either one specified
child of the sibling. At lag ten only one of those two choices
can use the marked owner.

## 1. What is observed

Use [Event.path](../../src/Alias29ExternalEvent.lean) 11–20.
Fix the entire target path and all ranks. Before taking a log
or requiring a site, a helper has a uniform start of width
2^b for b in {4,5,6} and independent fair turns. Work modulo
2049 with step(x,a) = 2x+a. The center on a date is the site
of the target. The sibling S on day t is the other child of
the center, at date t+1.

Condition on a positive [sameLog](../../src/Uniform2754HighSourceOrderedEventOrdActualLog.lean)
12–14 through t. This specifies [onS](../../src/Uniform2754HighSourceOrderedEventBStatus.lean)
at all dates through t and [resolves](../../src/Uniform2754HighSourceOrderedEventCompanion.lean)
at days strictly before t. The auxiliary predicate there may
depend on the fixed ranks. Assume the owner is off center at t.
For the pinned bound require its site at T=t+D, with D≥10 and
T≤45. In the free case take t≤45. Further tests must leave
the weights within this fiber unchanged. For example, tests of
turns after reaching a fixed pin site can be integrated out
when their conditional weight is constant on the fiber.

A site has two possible parents. Relative to the center on day
t the off-center parent of S is 1024+m where m is the missing
turn, the complement of the target turn. Relative to S the
other parent of step(S,β) is 1024+β. In particular an on-center
owner at t cannot supply either alternate child parent at t+1.
For the child bound we can drop the off-center hypothesis by
giving the on-center part zero weight.

## 2. Counting the strings remaining after the last observation

On a fixed log take the last d<t at which the owner was on
center or resolved the day. Split into prefixes up to the site
at d, before its turn. The following cases cover every prefix.

* From the center it must depart. A stay would put it on
  center at d+1, contradicting maximality or the off-center
  assumption at t. Its new displacement is ±1.
* From off center a visit to the sibling is forced if the
  rank test fails. This again leaves displacement ±1.
* From off center with a passing rank both turns resolve.
  One visits the sibling and the other sends. Both leave
  the owner off center at d+1, at distance at most two.
  **Keep this first bit free.** Revealing the send separately
  would change the count.

In the first two cases start counting after the forced turn
and put h=t−d−1. In the third start before that turn and put
h=t−d. In all three cases use b=0 in the formulas below.
After i free bits the absolute lifted displacement is at most
2·2^i−1 in the forced cases and 3·2^(i−1)−1 for i≥1 in
the paired case. The first possible subsequent alternate
parent of either target child is at i=10. Even a parent of
a child of S at date t+1 is impossible for h≤8, since
2·511+1<1024 measured relative to S.

If there is no such d, count the b start bits as well and put
h=t+b. Remove the target start. Two sites in the same initial
range of length 2^i are at distance at most 2^i−1. Thus
the first possible alternate is at i=11 in this case.

Write e=10 after an observation and e=11 at the root. Put

    H(i) = ⌈2^i / 2049⌉,     L(i) = ⌊2^i / 2049⌋.

A fixed initial site followed by i independent bits gives
consecutive integer positions. Any one residue has between
L(i) and H(i) representatives. The same count holds when
the first bits specify a uniform start. If h+1<e, both
events are impossible. Otherwise a lower bound for the
number of usable strings to the pin is

    N = L(h+D) − [b>0] H(h+D−b)
        − Σ_{i=e}^{h−1} 2 H(i) H(h+D−i).

Indeed, discard the target start at the root. At each
intervening date discard both off-center parents of the two
target children. Each parent has at most H(i) incoming
strings and at most H(h+D−i) suffixes to the pin.
The remaining strings stay off center and silent. Deleting
a parent even when its rank would fail only lowers N.
The paired first turn was already allowed on both branches.

Upper bounds for the two numerators are respectively

    [h≥e] H(h) H(D),            H(h+1) H(D−1).

Without a pin replace L(h+D) by 2^h, the root deduction by
[b>0] 2^(h−b), and H(h+D−i) by 2^(h−i). The numerators
become [h≥e] H(h) and H(h+1)/2. The half pays for the
additional bit at t. The [integer sweep](scripts/Uniform2754WorkerThreeHistory.py)
checks positivity of N whenever division is used and gives
the table by taking maxima over b≤h and h+D≤45+b, using
D=0 for the free case. The maxima are for these bounds.
They need not be attained as probabilities.

Average over prefixes to recover the log. Averaging over
any union of whole logs with the same hypotheses preserves
the bounds. Conditioning on an earlier exceptional witness
can cut a log and needs a separate argument.

## 3. Which child can a lag-ten marker supply?

Take t<j, T=j+1+i=t+10. Thus 0≤i≤8. For the pin use
[frame](../../src/Alias29PinCone.lean) 6,
[marker](../../src/Alias29ContactsFrontier.lean) 8–9 and
[orient](../../src/Alias29Geometry.lean) 45–47.
Translate the target site at t to zero, write p for its
next 10−i bits through day j in chronological order, most
significant first, and let 0≤x≤2^i. With XOR on the last bit,
the required residue is

    M = 2^i (p XOR 1) + (1024+x)              if p is odd,
    M = 2^i (p XOR 1) + 2^i−1−1024−x         if p is even.

A site z at date T−r reaches M exactly when the least
nonnegative residue of M−2^r z is below 2^r. The script
checks all 11,260 triples (i,p,x). It rules out the center
at t and a visit to S at t+1. If the off-center parent of S
can reach M, its first turn must send. Of the two alternate
parents 1024+m+β at t+1 it rules out β=1−m. For smaller
lags use [quiet](../../src/Uniform2754ChainRepairPhysicalQuiet.lean)
32–56 under its hypotheses.

Consequently two owners both at lag ten cannot supply
opposite children on the same day. If at most B owners
are at lag ten and q are available, the ordered pairs
involving such an owner cost at most

    B(q−1) / (255 · 511).

Here each other owner is either free, at a later pin, at a
lag covered by quietness, or at lag ten. Use independent
owner fibers, or average the resulting bound over a mixture
of such products. This bound is per day.

## 4. A joint bound inside a four-day block

Let I be a subset of four consecutive days on which
[Immediate holds and Direct fails](../../src/Alias29ContactsRepair.lean#L48-L55).
No helper visits S at t+1 for t in I. The two children
therefore need the two alternate parents at that date.
The parents are distinct by the formulas in §1.

**All 2|I| positions use different owners.** Relative to the
continuing target an alternate parent at t+1 has residue

    z = 2m−1 + 1024 + β.

Its distance is 1023 for β=m and 1024 for β=1−m.
At t+2 every continuation is within distance four of the
target, since each step doubles the difference and adds at
most one in absolute value after reduction. The next two
distances are at most nine and nineteen. None can be another
required alternate within this block. This proves injectivity
even when the prescribed marker list reuses an owner.

For a fixed target, ranks and product of owner histories at
block entry, let p(h,t,β) bound owner h's chance of supplying
the specified alternate on day t. Use the table by partitioning
the entry history into whole logs through t whenever the pin
hypotheses hold. Then a bound for the event on I is

    Σ_{injective f : I × {0,1} → owners}  ∏_{(t,β)} p(f(t,β),t,β).

This is a union bound over injections. Each product uses
independence between different owners only. In particular
for q free owners the result is at most the falling factorial
(q)_{2|I|} / 1024^(2|I|), zero for 2|I|>q.

The next day needs more care. If β=m, neither child of z is
the next center or its sibling. If β=1−m and the next missing
bit is m, the owner can resolve the next day by a visit or
a qualified send. If the next missing bit changes it can
instead enter the center. For that last case the entry
probability is one half only if the next turn is still fair.
At the last slot a known alternate remains information at the
next boundary. These facts explain why the injection bound
alone does not price all remaining days or the continuation.

## 5. Two integer examples

Take width 16, the all-zero target and a helper starting on
center whose first departure is the turn on day d. At date T
its lifted value is in [2^(T−d−1),2^(T−d)). Retain the single
residue of the pin.

* For j=20, i=x=1, T=22 the residue is 1027. At t=12 and
  d=1 there are 511 continuations in one log. Exactly 1050115
  can send. For d=2 there are 256, and 525571 supplies the
  alternate for child 1. These give 1/511 and 1/256 on
  their respective logs.
* For j=21, use three separate pins (1,x), x=0,1,2 at
  T=23 and a fourth free owner. All four depart on day 2.
  At block entry 12 their prior observations are fixed.
  None can resolve day 12 directly. Each pinned owner has
  511 continuations, of which exactly 1050116−x gives the
  alternate 1025 at date 13. This forces turn 1 on day 13,
  capable of sending to the sibling. None can supply 1026.
  The free site is uniform on [1024,2048).

In the second example let A mean a marked send is possible
on day 13, before testing its rank. Immediate on day 12
is exactly A together with free site 1026. Therefore

    P(A) = 1−(510/511)^3,
    P(Immediate at 12) = P(A)/1024 = 781831/136635218944,
    P(A | Immediate at 12) = 1.

Multiplying these two marginal probabilities would underpay
their intersection. This example leaves the combined block
bound open. A proof still has to price ordinary resolutions
alongside exceptional ones and carry any pending tests to
the next boundary.

## 6. Reproduction

From `docs/reduction`, using Python 3.11 or later, run

```sh
python3 -IB scripts/Uniform2754WorkerThreeHistory.py
```

The first three lines give the 144, 2,520 and 184 rows of
the counting sweep. The remaining lines check the lag-ten
geometry, four-day separation and both examples using integer
positions and exact fractions. No price calculation or
physical identification of a full schedule is assumed.
