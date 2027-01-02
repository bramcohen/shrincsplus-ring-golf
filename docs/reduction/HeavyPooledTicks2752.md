# Heavy. Pool the exact sums one lemma earlier

At 5e5a8d2f5 the current hH1_of_inputs has separate caps. They cannot
be exchanged through that theorem. However its conclusion has enough
slack for a different adapter using two existing general lemmas.

## Statement

Use the same event family A and helper marginal and cover hypotheses
as Uniform2752HeavyBillParts.hH1_of_inputs. Define S, E, M, F as the
actual four rational left sides of large_rows in Uniform2752LargeCut,
in order. Let R be the actual left side of the rest hypothesis of
he_of_counts in Uniform2752SpillWire. Thus E includes the failure of A,
R counts just the first 26 dates on A, and M counts dates 26..35 on A.

    S + 303597 + R + M + F ≤ 643788026
    ---------------------------------------------------
    10^6 * largeBill coreHeavy ≤ 71358/100

Proof. Apply he_of_counts with s = R and the reflexive proof R ≤ R.
This gives E ≤ 303597 + R. Apply large_rows A S (303597 + R) M F
with reflexivity for the other three bounds. Hence the scaled deep
charge is at most 643788026 / 2^20. Rewrite coreSplit and mul_add,
then add HeavyBillParts.both_le. The exact available deep budget is

    (71358/100 - 109 * 4002/4379) * 2^20
      = 2430299799552 / 3775
      = 643788026 + 1402 / 3775.

The result follows by rational arithmetic. This proof does not
recover the old component caps and does not need to do so when only
the hH1 conclusion is consumed.

## Consequences

Keeping S ≤ 5284316 and F ≤ 114961936 allows

    R + M ≤ 523238177.

The old two caps sum to 390189042 + 9286386 = 399475428. The gain
is 123762749 ticks. Even adding 303597 and 21242 to those two caps
would leave 123437910 ticks free. This last arithmetic is conditional
on the revised component estimates actually being proved. Do not
count a spill twice or erase the requirement for a common event A.

Alternatively, retaining the original R, M and S caps allows F up to
238724685. These are alternative uses of the same slack. They cannot
be added. If all three old R, M, F caps are kept, the sweep allowance
is 129047065. In each case the final charge is unchanged at most
71358/100. This is a change of proof at the hH1 boundary only, costing
zero additional μG. No scaled claim above that boundary is weakened.

The scalar adapter has constant arithmetic cost. A size saving needs
a cheaper supplier of the relaxed sums, for example a coarser joint
S1b first and middle certificate. Existing providers reused verbatim
give zero credit. Do not count an extra cut on top of Heavy.
