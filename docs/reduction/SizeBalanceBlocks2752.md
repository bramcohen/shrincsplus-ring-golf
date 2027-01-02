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
