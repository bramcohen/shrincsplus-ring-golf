# A tighter joint budget for the retained and late envelopes

## Approach

This is a paper option for RP-2. Keep the joint computation.
Use the stronger intermediate price it already targets. Spend the
resulting internal room on coarser contiguous upper envelopes for
both the retained and the late direct rows, following Cedar's
partition proposal. Each block would need a common proof bounding
each scaled row in the block by its largest published ceiling.
No proof or size saving is claimed for merely grouping rows.

## Budget

At `2a3215ed5da29177fb4c67402fa3bcd2501de380`,
Uniform2752CertificateJoint.certificate_joint weakens the result of
Uniform2752InteriorParamIntegrated.integrated from 4271/2 to
2530580843/2^20. The exact difference is 291346795/1048576 μG.
The live variant uses joint_of_rows and exactTotal, as does
unroundedJoint, but currently states the weaker conclusion.
Preserving 4271/2 through that path is a proof gap.

Use F = 1250, J = 4271/2 and L = 1326. Their sum is 9423/2,
exactly the balance in Uniform2752LocalFourHM1Fold.hM1_of_balance.
The 123/1000 allowance is separate from F. The proposal costs
zero extra μG at the outer bound, conditional on the three providers.
The same joint room cannot also pay for a coarser joint computation.

## Worked calculation

Run `python3 -IB docs/reduction/scripts/size_balance_blocks_2752.py`.
The script reads pairTicks and Six.ticks at the pin. Retained
loads 3 through 28 are in millionths. The late loads 7 through 28
are in ticks of 2^-20, separately for widths 16, 32 and 64.
Leave late loads through 6 unchanged. Keep the terminal price
117578906/10^6, projection 89609654/2^20 and incomplete price
384789314/2^20.

For an interval [i,j) charge its length times its maximum ceiling
less the sum of the original ceilings. The least extra cost for
k blocks on the first j rows is the minimum over i of this interval
cost plus the least price for k-1 blocks ending at i. The empty
prefix costs zero with zero blocks. Every partition has exactly
one last block, so this recurrence is exhaustive. Convolve the
three late frontiers by number of blocks. Only then combine with
the retained frontier in exact rational units.

The following results are measured by the script. With the
original joint price the minimum is 47 blocks. With the stronger
price the available room is 4911672315393/16384000000 μG.
The best 16-block premium is 26422382441/81920000 μG, too high.
The best 17-block premium is 24151254941/81920000 μG and fits.

| Sequence | Inclusive ends | Extra cost |
|---|---|---:|
| Retained | 10, 13, 15, 17, 23, 25, 28 | 115787925 millionths |
| Late width 16 | 11, 14, 16, 22, 24, 28 | |
| Late width 32 | 14, 24, 28 | |
| Late width 64 | 28 | |
| All late widths | | 187723624 ticks |

The retained total is 1249940548/10^6, below 1250.
The late total is 1385263151/2^20, below 1326. These are
sufficient ceilings assuming common block proofs exist.
The minimum only applies to the stated contiguous-max model.

## Remaining work

The block premise must bound the actual weighted row, including its
load-dependent normalization. Monotonicity of an unweighted transition
alone is insufficient. A shared derivation should keep width and
block fixed while carrying the actual load through the denominator.
The cost estimate is 17 common proofs plus 92 membership and
normalization checks. Kernel time, memory and net bytes are open.
Individual row proofs would defeat the proposed saving.

The current retainOfCommonBudget fixes F at 1136, while
weightedLateTicksAt fixes its final ceiling at 1199570944 ticks.
Both would need generalized consumers. The existing pairwise source
checks or their live equivalent remain necessary for the joint bound.
This route overlaps RP-2 in full. No bytes are added to the plan.

## Stress test with a shared opening page

A common bound on normalized states can be much weaker than a
common bound on the weighted fees. To see the distinction, fix
a late block ending at m and set U(n) = 2^(38n-151) for n ≥ 7.
Let P(n,k) denote the nonnegative opening page evaluated on origin k.
Suppose a single nonnegative X satisfies P(n,k) ≤ U(n) X(k)
for all n in the block and k ≤ n. Suppose further that

    U(m) sum_{k=0..m} choose(m,k) (u-1)^(m-k) X(k) ≤ Six.numerator(m).

Both assumptions are gaps. Under them, multiply the opening sum
at n by (2^38 (u-1))^(m-n). The factor 2^(38(m-n)) changes U(n)
to U(m), and the other factor changes each power to (u-1)^(m-k).
Increasing choose(n,k) to choose(m,k) and adding the nonnegative
missing terms gives the displayed upper bound. Use this bound
divided by the multiplier, then apply the original weight and
directFee divisor for n. Take the ceiling at the end.

Run `python3 -IB docs/reduction/scripts/size_balance_endpoint_2752.py`.
The script reproduces all 66 original late ticks for singleton
intervals. Measured with these conditional interval prices and the
same retained model, 32 blocks are needed. The best 31 cost an
additional 49591674257/163840000 μG, above the available room.
The best 32 cost 180252363903/655360000 μG, with seven retained
and 25 late blocks. At L = 1326 the late premium alone can be at most
192,872,249 ticks. The 24-block late optimum costs 195,974,276 ticks
and the 25-block optimum costs 166,991,343 ticks.

For a concrete obstacle, suppose one scaled the width-64 bound
at n = 11 by an extra factor while using m = 28. For the rerated
upper bound to meet the maximum tick ceiling over loads 7 through
28, this factor could be at most about 0.00030729, measured by
inverting the exact fee inequality. This is a condition on the
sufficient bound, not a necessity for the actual row. Keeping
separate opening sums may be cheaper than forcing a common endpoint.

In the existing APIs, retain_natural already accepts arbitrary
direct and terminal ceilings. The identity pooled_split likewise
precedes the fixed cap in pooledFitTicks. These provide entry points
for the two generalized totals. On the joint side, joint_of_rows
takes a variable total N, so exactTotal can still supply 4271 times
2^19 before division by 2^20. No changes to the final balance
inequality are needed.

## Keeping the individual origins

Cedar suggested retaining the binomial ratio for each origin. In
the Python model from SizeLateExact2752, write P(u,n,k) for the
opening value at width u, load n and origin k. At endpoint m, put
Z(k) = choose(m,k) (u−1)^(m−k) P(u,m,k). Reusing the normalized
endpoint without slack would charge the following numerator at n.

    sum_{k=0..n} Z(k) choose(n,k)/choose(m,k)
        / (2^38 (u−1))^(m−n)

This is an upper bound only if the normalized endpoint dominates
each required opening, or a separate argument controls the sum.
The following measurements are from
`python3 -IB docs/reduction/scripts/size_late_origins_2752.py`.
They test this price even assuming dominance. The second column is
the share of Z on origins 0 through 6, rounded down to parts per
million. The remaining columns are ticks rounded up.

| Width | Low origin ppm at 28 | 11 via 28 | Direct model at 11 | Largest published 7–28 |
|---|---:|---:|---:|---:|
| 16 | 963320 | 35393152064 | 4468564 | 62851985 |
| 32 | 997612 | 3986710557 | 413460 | 13041758 |
| 64 | 999884 | 38226654 | 3297 | 110437 |

With separate openings every modeled fee is below Six.ticks. The
smallest margins in width order are 13381, 761 and 5 ticks, all at
load 7. Summing the individual margins gives 46191787, 6591054
and 50032 ticks respectively. No part of this difference is
credited outside the model.

The replay also tests rounding each positive opening value x up to
a multiple of 2^d, with d the maximum of zero and bitLength(x−1)
minus the chosen precision. At six significant bits all 66 direct
fees still fit, with 46775416 ticks of combined margin. At five
bits the combined margin is 40598660 but seven individual ceilings
fail. These measurements round only the opening values. They do
not include propagation of rounding from deeper stages.

Even the exact binomial ratios cannot make this particular endpoint
price meet the flat maximum. The opening weight is concentrated on
the low origins, where those ratios provide little attenuation.

## Geometric scaling across loads

Try instead a common growth factor s in a load interval [i,j],
shared across all widths. Define

    H(n) = 2^(38n−151) s^(n−i)
    X(u,k) = max_{max(i,k)≤n≤j} P(u,n,k) / H(n).

For each width and origin through j the least sufficient
nonnegative bound of this form is X(u,k). This follows by division
by the positive scale and taking the maximum. Let D(u,n) be the
existing directFee multiplier, including the weight and divisor.
Charge the interval by rounding the following sum up once.

    sum_{u,k} X(u,k) sum_{max(i,k)≤n≤j}
        D(u,n) choose(n,k) (u−1)^(n−k) H(n)

All coefficients are nonnegative. Each term dominates the direct
model after substituting the definition of X. Subtract the original
Six.ticks in the interval. Minimize the difference over allowed
slopes, then use the last-interval recurrence above with all three
widths cut at the same loads. The old comparison counted width
blocks separately. Here one interval stores three opening vectors
and allows the suffix computation to use common load boundaries.

Measured minimum common intervals at the conditional room of
192872249 ticks are below. The slope menus include each preceding
row. The last column is the best premium with one fewer interval.

| Added slope choices | Intervals | Inclusive ends | Extra ticks | Previous |
|---|---:|---|---:|---:|
| 1 | 9 | 12,14,16,18,19,21,23,25,28 | 174827328 | 223803489 |
| 3/2 | 3 | 18,24,28 | 114578078 | 277539477 |
| 8/5, 5/3 | 1 | 28 | 37846064 | |
| 7/4, 2, 9/4, 5/2 | 1 | 28 | 37846064 | |

The single-interval solution uses s = 5/3 and leaves 155026185
ticks. It requires 87 opening bounds, one per width and origin
through 28, and 1221 candidate terms before pruning
(three times the sum of n+1 for n from 7 through 28).

The calculation fits an opening after evaluating all the model
pages separately. It supplies a necessary price screen for the
chosen form of bound on these pages. A common inductive proof
could require larger coefficients. In particular, it must handle
the n-dependent rates, state truncation in shift, terminal invoices,
both rounding operations and the additive 12 in Sat.advance.

## Testing sharing inside the recurrence

Run `python3 -IB docs/reduction/scripts/size_late_shared_2752.py`.
For loads 7 through 9 only, take the maximum at every stage,
after using the shared successor values. For each reachable
argument of fine or pool, evaluate the local recurrence separately
at every compatible load. A fine argument is compatible when
k+x+y+z ≤ n, and a pooled argument when k ≤ n. Divide each
result by H(n), keep their maximum, multiply back by the requested
H(n) and round up. The two trial scales have integer ratios
between successive loads. The reconstituted values are multiples
of unitSize n for slope 1 but need not be for slope 2. Page
dominance only requires an upper bound. In either case keep the
original rounding inside advance before taking the maximum.

On this finite recursion the comparison proceeds backward. At
stage 10 each invoice charge is included in its maximum. At any
earlier stage every requested successor dominates its original
value by induction. Low and the high tail are nonnegative sums
in the Python model. Both upward roundings are monotone. The
maximum at the current stage therefore dominates the original
value, including for arguments requested by an extra compatible
load. Blocks 2 through 10 share width 16, as in suffixPage.
Blocks 0 and 1 remain separate for each width. The following
tick totals are measured by rounding each fee up separately.

| Model | Width 16 | Width 32 | Width 64 | Total |
|---|---|---|---|---:|
| Six.ticks | 52144,263998,1030227 | 3306,17929,75144 | 26,140,582 | 1443496 |
| s = 1 | 239556,425517,646413 | 16334,30893,50184 | 135,249,397 | 1409678 |
| s = 2 | 77115,273956,832350 | 5258,19889,64618 | 44,161,512 | 1273903 |

The slope-2 choice spends 169593 fewer ticks in aggregate despite
exceeding the old price for loads 7 and 8 at every width.
Late.Rows.pooled_le already takes an arbitrary table q. Keep the
remaining rows unchanged and replace these nine entries in q,
proving the new per-row inequalities and total. This would
preserve the current outer bound without drawing on joint room.
For the earlier experiment with one rounding per interval, sum
the rational inequalities directly in pooled before rounding.

The Python trial measured 54593 shared state keys and 114192
compatible load evaluations at each slope. Keys count separately
by stage, branch, width where unshared, and argument. These are
work counts, not Lean timing measurements. Sharing the stored
values can require extra local comparisons. This would matter in
any kernel estimate. No byte savings are added to RP-2. Gaps are
the match to the Lean recurrence, induction for the states actually
visited, the larger-load trial through all stages and the proofs
of the fee and joint budgets.

## A necessary test at the two extreme loads

Run `python3 -IB docs/reduction/scripts/size_late_extremes_2752.py`.
The opening-only fit at 5/3 is insufficient. Repeat the shared
recurrence with only loads 7 and 28. Use either the same rate
at each stage or a rate 1 + (2/3)(10−b)/10 at stage b. The
latter agrees at stage zero and reaches 1 at the last invoice.
For either schedule, enlarging the set of loads cannot decrease
the shared upper value at any old argument. At the last invoice
this follows by taking a maximum over a superset. Inductively,
each old compatible comparison can only increase by monotonicity
in the successors. Any extra compatible comparison can only raise
the maximum. This reasoning requires the same scales on the old
loads and the same local recurrence.

The two endpoint loads together have a published allowance of
8962951 ticks. Measured by the constant-rate replay, they cost
438023985 ticks. Even subtracting the entire 52832873-tick margin
of all 66 separate comparisons from this excess leaves a lower
bound of 376228161 additional ticks. Rounding the complete sum
once could save at most 65 more ticks, since the sum of 66 ceiling
errors is strictly less than 66. The result still exceeds the
192872249-tick room. This excludes a single interval under the
constant-rate stagewise model at this allocation.

The tapered replay costs 461672022 ticks at the same two loads.
The identical subtraction leaves at least 399876198 extra ticks
before any change to rounding. Both tests measured 92884 shared
state keys and 115435 compatible load evaluations. This rules out
this taper too. These are negative feasibility tests for particular
bounds on the modeled pages. They give no lower bound on the
underlying event probability.
