# Paid totals on the installed carrier

Independent paper review of ReaderGateSuppliers2752 §4 at dd42e9cdd,
using ReaderLiveCounts2752 §1 at 307807da3, ReaderSuffixCharges2752
§1 at 18c7ca6ad and ReaderMiddleProbe2752 at 5fa590f48.
This checks the conditional application in 4.7.3.4–6. It requires the
physical estimates of 4.4.3–5, including their eligibility hypotheses.

Write S f for the sum over exterior, first key half and second key half
in ReaderGridPPop2752 at 339386afd1. Write dᵢ,mᵢ,aᵢ for the three Hit
indicators and hᵢ,zᵢ,uᵢ for the corresponding contributions of the
optional kind to liveH0, liveZ and liveHu. All six vanish off usability.
The exact three conclusions in the caller's scope are

```lean
(eD : (∑ ω, ∑ a, ∑ s, D0 ω a s) ≤ ∑ ω, ∑ a, ∑ s, H0 ω a s)
(eM : (∑ ω, ∑ a, ∑ s, M ω a s) ≤ readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s)
(eA : (∑ ω, ∑ a, ∑ s, A ω a s) ≤ ∑ ω, ∑ a, ∑ s, Hu ω a s)
```

For each of the six summands restrict S to the live subtype and
reindex by link. Hold both column coordinates fixed through this
change of variables. Reducing expanded gives the member's suffix run
at i, hence the same strict history and cache flag. The gate updates
preserve Q and zavail, M and hid, and U respectively. Compute the kind
using the same policy choice at this run, including the First override.
One needs the choice on the transported member throughout. A comparison
using the old table to recompute the choice would require an extra lemma.

The two unused coordinates Tables D and spare now contribute their
cardinality product to both sides. Keep the row tickets in the sum
until applying the decoder fibre identity. In particular one may group
by the relevant pre-answer context separately for each estimate. The
common factor multiplies each resulting inequality by a nonnegative
number, so no nonempty-fibre premise is needed for this step.

Thus the deep and quarter classes of 4.4.3 give S dᵢ ≤ S hᵢ and
the packet classes of 4.4.5 give S aᵢ ≤ S uᵢ after summing their
respective partitions. For 4.4.4 apply the destination marginal to
mᵢ and zᵢ separately. With the projected probe comparison on supported
lifts, partial_eM gives S mᵢ ≤ readerGamma * S zᵢ. Equal one-point
laws alone would leave the comparison unproved.

Sum each inequality over range N. Commute this finite sum past each
of the three indices in S and collect the constant by mul_sum. On
the left the inner sums are D0, M, A by definition, retaining multiple
hits. On the right kindCount gives H0, Z, Hu even when N is zero.
This also explains why substituting the existential indicator into M
could invalidate its other use in hKb. The larger readerGamma' occurs
in budget alone.

Together with [BlockReview2752](BlockReview2752.md) this accounts for
all nine applications in 4.7.3 for a single draw. The conclusions
are conditional on the named inputs and give no new checking credit.
