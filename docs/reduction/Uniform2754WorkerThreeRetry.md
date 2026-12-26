# Exhaustion and the price of an honest retry

**Paper proof, unrefereed. Items 17a, 17b, 17c and 17f.**
Write G for the good key event. Under the address hypotheses
of [Resampling](Uniform2754WorkerThreeStationary.md) and the
fresh-visit average in §1, the probability of G and exhaustion
is at most Pr(G)·2^−395. With the three local price inequalities
in §3 we also obtain a bound on the exponential cost weighted
by G. Section 5 gives the precise additional test for a full
moment.

Use the same finite table, tape, counters and history as in
[Resampling §1](Uniform2754WorkerThreeStationary.md#1-the-finite-inputs).
All bounds are at a fixed key. A live step has n+1 attempts,
k+1 slots and j=26−(k+1) failed entries, so 0≤j≤25.
In particular, at k+1=26 the list is empty even after many
skips. This supplies the first-slot condition.

## 1. Which average is required

At every ready history and environment take a uniform pair
(b,u) consisting of a digest word and an outside table. By
[Resampling §4](Uniform2754WorkerThreeStationary.md#4-a-common-frame-for-rates-and-prices)
we may evaluate the decision on the common frame. Assume
[`FreshVisitAvg`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/Uniform2752FreshVisitAvg2.lean) with
[`FreshRetry.ceiling`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/FreshRetry2752.lean), namely

    E_{b,u} [retry] ≤ (1320465/10^11) · sumShare + j · 683/10^16.

This is conditional on the old retained information. Both
fresh inputs are averaged together. The old table may have
arbitrary answers on its unretained coordinates.

A skip occurs precisely when selection is absent. By the
[digest count](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/Uniform2752DigestCensus.lean) and
[selection bound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/Uniform2752DigestRates.lean) its
probability is at most 1−(acceptance−j·lastMax). Indeed each
exclusion fixes at least the last coordinate. Its selected
mass is at most lastMax, and the union bound uses at most j
such exclusions even if they overlap.
Let C(m) be m times 197·64·2^46·255^15·16773 divided by 2^256.
Then acceptance=C(512²·29·4992·2160) and
lastMax=C(512²·813696). For the fresh ceiling use

    sumShare = (9039/2^19 + 8241/2^23 + 8614/2^28 + 6735/2^34) / 10000
             = 313625551 / 171798691840000.

The inputs are the [four shares](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/Uniform2752ScreenCensus.lean)
and [bit counts](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/Uniform2753ScreenRates.lean) combined in
[`CarryPath.share`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/Uniform2752CarryTable.lean) and
[`sumShare`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/FreshRetryRows.lean). Substitution gives
the two pairs of bounds used below.

| Prior failures | Non-skip probability at least f | Retry probability at most c |
|---|---:|---:|
| 0 | 13204647 / 10^12 | 24106 / 10^15 |
| 1 through 25 | 123456 / 10^10 | 25814 / 10^15 |

For the second row it suffices to check j=25, since the
selection lower bound decreases and the retry upper bound
increases. See also [the two comparisons](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/Uniform2752PaidRatesTight.lean).
Both f are at least 1/81920, hence at least 1/120000.
Both c are at most 1/10^10. Use those last two relaxations
for exhaustion only. The cost calculation uses the displayed
rows.

## 2. Exhaustion with a prefix weight

Take s=1−1/120000 and r=1/10^10. Define

    H(0,k) = H(n,0) = 1
    H(n+1,k+1) = s H(n,k+1) + r H(n,k).

For each prefix weight W at counters n,k and a fixed history,

    E[W · exhaustion] ≤ E[W] H(n,k).                          (1)

At either zero counter the loop has exhausted. At a live
step split by the exact decision. Issue contributes zero.
By [retention](Uniform2754WorkerThreeStationary.md#6-passing-to-each-successor),
on each continuing cell the new weight is a prefix weight.
Induction on n prices skip with H(n,k+1) and retry with H(n,k).
Both coefficients are nonnegative. By the weighted resampling
identity their respective masses are at most s E[W] and r E[W].
This proves the stated recurrence for the upper bound. See
[`Access.limitBy`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/RetryPrefix2752.lean).

The two boundary equalities and the recurrence with equality
are the three premises for [`frames_tail`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/Uniform2754RetryFrames.lean).
In its rejection-count notation put a=26−k. A retry changes a
to a+1, while a skip leaves a unchanged. The initial evaluation
at a=0 is [`RetryH.tail`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/Uniform2752RetryH.lean) at N=2^25,
k=26, giving H(N,26)≤2^−395.

For an independent check let A=s+r and B=r/(1−s). The function

    U(n,k) = A^n + B^k

is at least one on both boundaries. On the interior it
satisfies the same equality as H since sB+r=B. Thus H≤U.
Upward rounding as in §6 gives U(N,26)≤99086·2^−420 < 2^−403.

Initially W=1_G is admissible. The history is empty, the key
test depends only on protected coordinates, and readiness
is needed only where W is positive. Thus (1) gives the joint
bound stated at the start. Transfer to actual signing failure
still requires that on G every return without a signature
implies exhaustion, with the finite domain and replay
obligations of [`gives_up_joint_avg_weighted`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/Uniform2752GiveUpJointAvg.lean).
The bound on the other key event is separate.

## 3. Paying for the same draw

Use the [signing rate](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/HonestCostTransfer.lean) z=2^(16/Bs)
at Bs=3744996. The [keygen budget](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/ShrincsGolf/Parameters.lean)
is Bk=395263. Let

    room = Bs−Bk−1 = 3349732
    V(l) = z^room                      for l=26
           z^(room+7060)               for l<26
    I = strictOffers · z^3021005
    R = z^2500000.

Here [`strictOffers`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/RetryAllowance2752.lean) is the
product of the [four strict multipliers](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/Uniform2752BridgeStrict.lean),
11921100467, 11974504509, 11976707271 and 11963683173,
each divided by 10^10.

At each ready point use the [joint draw](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/PaidPrefixPrices.lean)
of (b,u). Write C for its block charge and p_D for the mass of
decision class D. The remaining local cost input consists of
three [`Quote` inequalities](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/PaidAbsolutePrices.lean),

    E[1_skip  z^C] ≤ p_skip  z
    E[1_issue z^C] ≤ p_issue I
    E[1_retry z^C] ≤ p_retry R.

All expectations here are on that same draw. The charge includes
the current visit even if the signer stops on this draw. When
a class has zero mass its inequality holds automatically.

Write v=V(k+1), v′=V(k). The expected charge factor times the
continuation price is at most

    p_skip z v + p_issue I + p_retry R v′
    = I + p_skip (z v − I) + p_retry (R v′ − I).

The two differences are nonnegative, as checked below. Since
p_skip≤1−f and p_retry≤c, it suffices to prove

    (1−f) z v + (f−c) I + c R v′ ≤ v.                         (2)

The use of f−c in (2) follows by substitution in the affine
expression. No upper estimate p_issue≤f−c is assumed. The
first row uses v′/v=z^7060. Every later row has v′/v=1.
See [`history_step`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/RetryHistoryPrices.lean) and
[`paid_of_rates_avg`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/Uniform2752PaidFromAvg.lean).
The latter needs just the prices and two rates on the joint
draw. Section 1 and the local frame comparison supply those
rates under `GateCore` and `FreshVisitAvg`.

## 4. Induction for the moment

Fix the paid state (h,w). The remaining random inputs are the
outside table g and the fresh tape for the remaining attempts.
Let M(g,n,k,h,w) be the [exact tape mean](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/PaidRetryMoment.lean)
of z raised to the blocks still to be paid, excluding setup.
For every paid prefix weight W,

    E_g [W(g) M(g,n,k,h,w)] ≤ E_g[W(g)] V(k).                    (3)

At zero fuel or zero slots M=1≤V(k). Otherwise draw b first
and split by the exact decision including the successor state.
Issue has suffix price one. On each other cell use induction
with W multiplied by the charge factor and restricted to that
cell. This is allowed by
[Resampling §6](Uniform2754WorkerThreeStationary.md#6-passing-to-each-successor).
The resulting price inside the weighted expectation is the
one-step price on the original g. At each fixed b the second
weighted identity of [§3 of that note](Uniform2754WorkerThreeStationary.md#3-prefix-weights-and-zero-mass)
allows the outside redraw. Average over b again. At each g in
the support of W the price on this joint draw is at most v by
(2). This proves (3), the argument of
[`PaidLoop.Access.estimate`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/PaidPrefixMoment.lean).

A single g serves the entire actual loop. The redraw was a
change of variables in an expectation at the indicated state.
Neither the retry rate nor the one-step cost at each fixed
original table needs a bound on its own.

## 5. The initial weight and the two key events

Take a common finite table for all messages at the fixed key.
It must include every required query and pool, as in
[the signing average](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/PaidSignAverage.lean). Start at
the empty history and the zero tape. Let a be the setup charge
including any terminal reserve. For `bridge2` it is T.setup.
More generally assume it is a function of protected outside
answers at the start. Then W(g)=1_G z^a is a prefix weight.
Use (3) and the tape equality to obtain

    E[1_G z^(a+loop blocks)] ≤ E[1_G z^a V(26)].              (4)

The real run must still be dominated by this count on G. The
left side of (4) includes the charge of a failed run on G.
A key event of small probability alone gives no upper bound
on its exponential cost. In particular
[`PrefixEvidence.start`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/PaidSignPrefix.lean) requires
readiness for every table. Readiness containing G does not
supply that field when the test can fail at this key.

Here is a sufficient test for the full [`AverageSign`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/SignAverageMoment.lean)
interface. Use the paid count on G and a count L covering the
actual machine cost on the other event. Besides path coverage
require, at this key, with the message also averaged,

    E[1_G z^a V(26)] + E[1_{¬G} z^L] ≤ 2^16.                  (5)

This permits the two counts to be correlated with the key
test. Define the model count by cases on that test on the
original table. Its moment is the sum of the two event
contributions. Equation (4) bounds the first and (5) finishes.
Both domination conditions must include early stops.

For example, (5) follows if the second term is at most
E[1_{¬G} z^a V(26)] and setup is covered everywhere by the
keygen charge K plus one, with E[(2^(16/Bk))^K]≤2^16.
Indeed for t=Bk/Bs,

    z^a V(26) ≤ ((2^(16/Bk))^K)^t (2^16)^(1−t)
               ≤ t (2^(16/Bk))^K + (1−t) 2^16.

This is [`initial_of_keygen`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/PaidRetry2752.lean).
With an all-table proof one may instead take G universal.
For a particular image the key and setup comparison, the
local prices and the coverage of the actual run remain inputs.

## 6. Reproducing the arithmetic

[RetryNumbers](scripts/Uniform2754WorkerThreeRetryNumbers.py)
uses only integer and rational operations. It checks all 26
lengths for §1. To bound a nonnegative power it represents x by
an integer in units of 2^−768. It squares and multiplies by
the binary digits of the exponent, rounding each product down
for a lower bound or up for an upper bound. Nonnegativity
preserves the direction by induction. The tail calculation
rounds A and B upward first.

For (2) bracket z by bisection on [1,2]. At a proposed lower
endpoint require an upper bound on its Bs-th power at most
2^16. At an upper endpoint require a lower bound at least
2^16. The script makes 112 such decisions. With v=z^d and
v′=z^e it uses the positive lower bound on z^(d−3021005)
to bound I/v from above. This ratio is at most one. Since
z≥1 and e≥d, both differences in §3 are nonnegative.
Bound R v′/v using the upper power at 2500000+e−d.
The resulting certified lower bounds on one minus the left
side of (2) divided by v are

| Prior failures | Lower bound in units of 10^−18 |
|---|---:|
| 0 | 10,214,987 |
| 1 through 25 | 125,493,977 |

Run from this directory with assertions enabled.

```sh
python3 -IB scripts/Uniform2754WorkerThreeRetryNumbers.py
```

This verifies the inequalities for the specified prices.
The three event-weighted quotes are hypotheses of the
comparison.
