# Forced departures after a later entry

**Conditional paper result, unrefereed.** This extends the
departure comparison of [Release](Uniform2754WorkerThreeRelease.md)
to helpers that start off center. It pays for all lost hits
within one prefix block, including several different cut
dates. It leaves the entry day to the remaining helpers
unless a separate charge covers it.

## 1. Experiment and hypotheses

Take a full prefix block with dates a through a+3<j, and
number its days 0 through 3. Start with a set P of already
paid days. On the other days require Direct or Immediate.
Take the resulting indicator times a nonnegative increasing
function v of the exit center count. Fix target turns and
a tile list with its repeat pattern. Sum over the injections
of m distinct heads into q helpers with the original factor
(q)_m outside their uniform average.

Use the completion experiment of Release §1. At entry,
reveal the earlier assignments and observe labeled pasts
without using the remaining assignment. Assign the heads
with cuts in this block uniformly without replacement from
the unused labels, inside the average. Keep the current
target and helper words independently uniform on the
block alphabet. The following comparison uses the same
positive entry slice throughout.

For a first pin at T=j+1+i write d=T−11−a. Only cuts
0≤d≤3 matter here. Since a+3<j, these have 0≤i≤9.
In experiment A an owner on center at its cut must leave
there. As in Release, allow this resolution even when
the completion fails. In R replace its departure at the
cut by a fair turn, then use ordinary centered transitions
up to departure or exit. Share the earlier path. Keep
the other paths unchanged, including the treatment of
an owner off center at its cut. The latter treatment
still needs its own bound.

Assume the following on the entry slice, for each
assignment in the average.

* A helper starting off center has probability at most
  1/1024 to enter at any specified active u before its cut.
  It cannot enter from off center on an inactive day.
  From entry through the hypothetical turn at the cut
  use independent fair turns in R. A helper already on
  center uses the same fair turns from block entry.
* A specified cold partner at a date a+u with u≥1
  costs at most 1/128. Use the site and history hypotheses
  of [Reset §§2–3](Uniform2754WorkerThreeReset.md).
  The helper experiments factor on distinct labels at
  fixed target turns and assignment. There is no test
  of the current rank words in these site and turn costs.
* The remaining test after deleting the specified owners
  uses the target word only at unpaid digits and does
  not use the removed owners' current words or turns.
  The bounds on the remaining experiment below must hold
  uniformly for these deletions.

A hot site specified at block entry can enter with
probability 1/2. It cannot be included among the ordinary
off-center starts in the first hypothesis.

## 2. Which days can be lost?

Call a hit lost if an owner supplies it in A but does not
in R. An owner on center at its cut d can lose only day d.
It must stay in R on d and fail that rank. Its exit
contribution in A is zero. There are two possibilities.

* It started on center and stayed through d. Allow it
  to have paid every day 0 through d.
* It entered on u<d and stayed through d in R. It cannot
  hit on u. It can supply days u+1 through d, and possibly
  the hot alternate H at date a+u for Immediate on u−1
  when u≥1. To use this last contribution without a
  direct hit, a different helper must supply the cold
  alternate C at the same date.

Indeed an earlier departure, an earlier off-center
sibling parent or a still earlier alternate would keep
this owner near the center, unable to enter from a distant
site at u. A visit to the sibling is already a direct hit.
When the owner enters from off center it is at the other
parent of the continuing child. This is H for the preceding
day only on a change of target turn. A cold partner at
that date has no other relevant contribution in this
block, by the distance argument of
[History §4](Uniform2754WorkerThreeHistory.md). In
particular it cannot be one of the selected owners
losing a hit, or serve another date as cold partner.

## 3. Select charges in decreasing date order

Start with the mask P and weight one. Scan d=3,2,1,0.
Always keep the branch that skips d. If d is already
paid or no cut is possible there, skip it. Otherwise
also allow the branches below. Write c for the number
on center at block entry. Set b_d=m, except b_d=1
for age zero on the three lists in Release §4.

| Selection | Add to the paid mask | Multiply by |
|---|---|---:|
| Initially centered | 0,…,d | (c b_d/q) 2^(−d−1) |
| Entered on an active u<d | u+1,…,d | b_d 2^(u−d)/1024 |
| Same entry with a cold partner, u≥1 and u−1 still unpaid | u−1 and u+1,…,d | (b_d 2^(u−d)/1024)(q−1)/128 |

The centered selection ends the scan. After an entrant
resume at u. Each selected day removes one departing
owner. In the last row also put aside the cold partner.
A partner can be padded back by one available off-center
slot if the residual bound permits it.

To see the coverage, take a successful sample of A.
Whenever an unpaid day has a lost hit, select one owner
losing it. Use the last row if an unpaid earlier day
uses that owner's H together with a cold partner. Pick
one such partner. For days already paid at that point
no further selection is needed. A hit from a selected
owner can only affect the listed days. A selected cold
partner affects only its own pair. Any other lost hit
is on a paid day by construction. Thus after the scan
the remaining owners in R supply the unpaid tests.
Their exit count dominates the one in A, since all the
removed owners exit off center in A. The empty selection
is bounded by the unmodified R. Summing over choices
only increases the charge.

The turn probabilities in the table count stays in R,
including the stay on d. For a late entrant there are
d−u such turns. The cold partner has at most q−1 choices.
At fixed assignment each late date has at most b_d
choices. Bound those counts first. Then average the
single possible centered selection over the assignment,
using c b_d/q from Release §4. This order does not
require independence between assignments of different
heads. The site and turn bounds used for the chosen
owners must hold before filtering on success of the
other days.

## 4. Finish the rank and residual calculation

Let S be the set of selected dates and M the final
paid mask. For the block alphabet A₀ define

    f_d(x) = #{y in A₀ : y_d < x_d} / |A₀|,
    L(S,M) = max_z E_x [∏_{d in S} f_d(x) | x outside M equals z].

Take x uniform in A₀. Restrict the maximum to projections
z of positive mass onto all unpaid digits. These digits
may be nonconsecutive.

Fix a proposed selection, including the labels and dates,
before asking if it succeeds. Use the site and turn bounds
in §1 without any rank condition. For fixed x each required
loss tests the current word of a different owner. Its
chance is f_d(x), and independence of those words gives
the product. The residual test uses none of those words.
After averaging the remaining helper randomness, its
nonnegative weight g depends on x only through z. Thus

    E_x [g(z) ∏_{d in S} f_d(x)]
      = Σ_z Pr(z) g(z) E_x [∏_{d in S} f_d(x) | z]
      ≤ L(S,M) E_x [g(z)].

This leaves the original target-word average in the
residual experiment. It requires neither independence
of target digits nor a bound for every fixed z on the
residual price. A test of any paid target digit in the
remaining experiment would need a finer projection.

Write B(M,k,e) for a bound on the remaining mean with
paid days M, k departing owners removed and e initially
centered owners among them, including the allowed padding
of any cold partners. For each nonempty selection with
table weight w add

    w L(S,M) B(M, |S|, e)

to the price of R. The hypotheses of §1 allow this order
of integration. For a matrix bound one may group identical
(M,|S|,e) after multiplying by the joint rank factor.
In the trial the residual uses q−|S| slots, c−e centers
and the original block fees. At the overflow index use q
as the count multiplier and the residual overflow bound.
This requires a padding proof covering every residual
count, including the loss of one center at the threshold.

## 5. Checks and limits

Run from `docs/reduction` with Python 3.11 or later.

```sh
python3 -IB scripts/Uniform2754WorkerThreeEntrants.py
python3 -IB scripts/Uniform2754WorkerThreeRanks.py
```

The [check](scripts/Uniform2754WorkerThreeEntrants.py)
enumerates all 524,544 initial sites and pairs of four-bit
turn words after translating the initial target to zero.
It checks each centered stay that can turn into a lost
hit and every completion after the forced departure.
It also checks 3,360 combinations of initial masks and
possible loss sources, including all four days losing
hits. The site probabilities are separate arguments.

The [rank check](scripts/Uniform2754WorkerThreeRanks.py)
reads the three alphabets using [Release](scripts/Uniform2754WorkerThreeRelease.py).
It counts the words below each target digit, multiplies
those counts on S and groups by z. It checks all
3 · (3⁴−2⁴) = 195 choices of class and ∅≠S⊆M. Use
`--rows` for the class, S, M, numerator and denominator,
with day d represented by bit d. Paying any additional
digit coarsens the partition, so the maximum cannot rise.

On the 99 choices with at least two losses the ratio

    L(S,M) / ∏_{d in S} L({d},M)

ranges from 8026703231625/159153973985017 at class 0,
S=M=15 to 1057701/1080545 at class 2, S=M=5. This
comparison is specific to these alphabets and uses
the same M in every factor. Substituting the earlier
single-loss bounds conditioned only on digits after d
would give a product below L(S,M) in 62 of the 195
cases. The price uses L(S,M) itself.

This comparison is confined to full transition blocks.
It does not prove the price of R, the uniform bounds B,
or the assignment and word hypotheses on a history that
retains a pending test. The forbidden block and the
suffix remain separate.
