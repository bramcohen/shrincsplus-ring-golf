# RA-01 — Concrete stage coupling audit

Verdict on ConcreteStageCoupling2752.md at 37b5916acc, against the Lean
interfaces at 8e9ad14dcf. All counts below are exact, measured by unfolding
the cited declarations and evaluating the sums. Decimal margins are
rounded measurements. This is a paper audit.

## SOUND — joint split and uniform marginals

Section 3.1 applies the split on the whole product. Summing a physical
integrand over the nonempty uniform auxiliary factor multiplies it by one.
This applies to the entry mass and final integrand even when goodness
depends on both coordinates. In §3.2 the owner embedding is fair by the
sum-index equivalence, fair_embedOwnerTape and the independent identity
on the two bands. After ordinalCoupleEquiv the output arrays are jointly
uniform. Bound the good-success integrand before dropping its indicator.
Then scratch disappears from the HT majorant by averaging a constant.
There is no additional residue exponent. This reasoning does not assume
that scratch stays uniform after conditioning on success.

## NOT SOUND — cardinalities in §§3.2–3.3

SignLogCapMomentHTCouple2752 defines TreeSite at a leaf as Empty.
At a join both its cardinality and resCoords add twice the child capacity
to the two recursive counts. Hence they agree by induction. The smallest
witness is a leaf of width eight, where the script counts eight instead
of zero. The child outputs already have positions at the parent join.

| Shape | TreeSite | Offers | Total in displayed type | Total with only leaf scratch |
|---|---:|---:|---:|---:|
| HT0 | 95406 | 898520 | 993926 | 993926 |
| HT1 | 101520 | 1090041 | 1293081 | 1194537 |
| HT2 | 101064 | 1328199 | 1530327 | 1433359 |

The displayed double-tip type uses two TreeSite copies. For leaner
scratch count the leaf widths once. In Uniform2752Trees.ht1 the leaf
sum is 2976. The ordinary c has 192, short has 96, d has 384, e has
768, f has 1536, g has 288, h has 672. Thus f + e + h gives 2976.
For HT2 it is 512 times eight. The script counts the leaf sum twice
in the double-tip totals. The stated resCoords bound itself passes.

SignLogCapMomentOwnerCouple2752.ShpSite charges each non-root cap
once. Use Calls.shape, Uniform2754Search.shape4 through shape6 and
Uniform2754Owner.ownerShape. The root children have cap 9667 each.
The script uses the cache allowance 12250 and omits half outputs.
For the lists below, sum entry i times 2^(i+1) starting at zero,
then add 722181 and seven times the sum of the final two weighted
entries for the expanded total.

| Width | Non-root caps | ShpSite | Expanded total |
|---|---|---:|---:|
| 16 | 9667,2319,1183,616,25,5 | 49050 | 779071 |
| 32 | 9667,2319,1183,162,274,17,5 | 51162 | 785439 |
| 64 | 9667,2319,1183,162,77,211,15,5 | 59834 | 804415 |

## NOT SOUND — quarter-site probability

For the fixed observed run in #620 two untouched entries are independent
uniform answers. Alias29Scan.merkleNodeOf has support of size at most
131 times 2^120. Their collision probability is the sum of squared
node masses, at least 1/(131 times 2^120) by Cauchy–Schwarz. This
alone exceeds the proposed 2^(-129) upper bound even before including
matches with visited nodes. Use expanded_loss on the uniform joint
marginal. It gives no such per-physical-run bound. The old universal
condition still fails on this example whenever it includes that run.
The run alone gives no lower bound above the stage budget on excluded mass.

## CONDITIONAL — defect bills and physical traversal

Measured by running ConcreteStageCoupling2752.py with its four source
inputs at 37b5916acc. The toy permutation passes all 4096 inputs.
The four secondary slack percentages reproduce for the hard-coded
repeat counts. The last column of §3.4 does not reproduce. Evaluating
bad_q minus stage_loss[s], bkt, veto and miss_old in the script's
Fraction arithmetic gives, in order, approximately 1.833732e-7,
2.097420e-8, 5.165320e-10 and 1.900560e-11. All are positive.
For stages zero and one the script only checks fail_q below 1/1000.
It never constructs a failure cover or checks the full surcharge theorem.

The per-cylinder carry argument in Theorem 3.3 works if the partition,
carry range, goodness and work domination premises hold. The HT scratch
argument likewise assumes domination. Neither the toy swap nor the
budget arithmetic proves freshness against every earlier packet,
ordered cursor simulation, or the first stopped defect cover.
In particular show where requests beyond the old offer cap are handled
in the enlarged failure calculation. The displayed offer indices end
at the old cap. A separate conditional continuation estimate would
also suffice. These are gaps in the installed four-stage claim.
