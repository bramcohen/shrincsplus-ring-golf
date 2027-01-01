# L.4.6 late incomplete bound source audit

**SOUND at the source interface** at
`0f2ed543ee1346be7121a642dc584fe29b60a3f6`.
`Uniform2752LateProductFastDP` exports
`Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows.weightedIncompleteFastDP`,
of type `pooled incomplete ≤ (384789314 : ℚ)).
It has no explicit premises. The single decision theorem in
`Uniform2752LateProductFastDPCheck` still needs VM validation.

`checkAllTriples132` builds the rate data once. It checks the
six combinations of widths 16, 32, 64 and flags 0, 1 for
each load from 7 through 28. Its length of 22 times six gives
132 triples. A triple verifies all eight banks, seven bank
links and their rate fits, the terminal fit, and the final
integer bound. The nested Boolean conjunction is extracted
on the exact six width and flag branches, at list position
n − 7. No default branch is counted as a successful check.

In `checkTripleDP_sound`, the terminal one-dimensional
recurrence is the restriction of the certified
two-dimensional recurrence to the lane l = 0, with zeros
on the other lanes. The triangular iteration for the earlier
blocks agrees with the applicable `stepNat2D` on the
shrinking domain. Each cell uses the current cell and its
two immediate upper neighbours, all present in the preceding
triangle. The maximum includes the cases of zero, one or
two special transitions when enough steps remain.

The terminal proof establishes domination of the model
page at block 8. For blocks 7 through 1 the rate and link
checks feed `Series`, using the certified contraction,
upward rounding and the per-cell unit allowance. An empty
channel gives a zero contraction bound and the explicit
unit allowance. The block-zero proof computes the
initial false-channel page with the same ordering of
coefficients as the weighted root sum. With these data,
`root_le` bounds the starting page by the average of that
false-channel page.

`totalCostList_eq` connects the integer numerator to
the same `n.choose k * (u-1)^(n-k)` weights. Dividing
the checked upper numerator `(price n u c + 1) * (u^n * 2^20)`
by `2^212 * u^n` yields `(price n u c + 1) / 2^192`.
Positive width justifies the divisions. This is the
`RootBound` statement consumed by
`weightedIncomplete_of_root` for the two days 32 and 33,
whose final pooled inequality is the stated cap.

The import correction at `b12e999b103a3df0c299246a7c697a5a1f22684a`
is already reflected in the recorded source. Its DP core
imports `Uniform2754LateProductCache` for `fastPeak`.
The import correction preserves the certificate proposition.

Source audit only. No VM time, memory or axiom result
was verified. Certified value and Lean source deltas are zero.
