# Affine targets for the FinalP product cells

This paper comparison tests a shared target interface for the 33 chosen FinalP product cells. It keeps the existing mean, fee and diagonal column caps. It measures the room available to a replacement proof. It makes no claim that the current cell proofs or source dependencies can be removed.

## Existing boundary

`Uniform2752ColumnsTargets` supplies `tgt33 k i = (m, H₂, f)` to `columnsD3`. At a chosen cell the mean and fee rates are exactly `Load.unitCap k` times `m` and `f`. The diagonal rate is bounded by the same factor times `4H₂/7`. At every other cell the existing literal supplies the mean and fee and the diagonal bound is the smaller of half the mean and the fee. The three caps are checked after weighting by `Load.commonPrice` and multiplying by the draw ratio. The fee cap already includes the separate `30980811 / 151000000000000` charge.

The replay `docs/reduction/scripts/finalp_column_envelopes_2752.py` computes these sums with exact rational arithmetic. The targets, literals, pooled bank and price constants match the source at `696ed294df50`. Against the existing caps the measured remaining amounts, rounded down to six decimal places in μG, are 1,545.503274 for mean, 0.808045 for fee and 11.996996 for diagonal.

## Grouping estimate

Keep each chosen cell's fee target exactly. Within a width, divide the mean and diagonal targets by that fee and form intervals of consecutive loads.

- For a constant envelope, use the maximum ratio in the interval.
- For an affine envelope, take the chord between the first and last ratio and raise its intercept enough to cover every interior ratio. A singleton uses its own ratio and slope zero.

Multiply each envelope value by the original fee target again. Every charged column now has a pointwise upper bound on the published target. Summing the increases against the spare budgets gives the following exact-arithmetic screen. The excesses shown are rounded up in μG.

| Envelope | Minimum intervals | Extra mean | Extra diagonal | Width 16 ends | Width 32 ends |
| --- | ---: | ---: | ---: | --- | --- |
| Constant | 21 | 201.669580 | 10.585013 | 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 27 | 13, 15, 17, 19, 21, 25 |
| Affine | 6 | 258.948115 | 6.752747 | 12, 15, 19, 27 | 17, 25 |

The replay minimizes the diagonal excess for each width and interval count, then merges the two counts. With 20 constant intervals the minimum diagonal increase is greater than 13.076500 μG. With five affine intervals it is greater than 13.189890 μG. Each is larger than the available diagonal margin, irrespective of the mean cost. The reported minimizers within the diagonal cap also fit the mean cap. Neither route changes the fee sum or increases a public cap.

A shared proof still has to bound the actual per-cell terms. In particular, `TBounds` takes a bound on `H₂`, so the diagonal envelope must be converted back by the factor `7/4`. The affine coefficients above come from the published targets and do not supply a uniform proof for the 33 fee bounds or for the weighted receipt readouts. A candidate producer needs those proofs and a paired size and kernel check before any source cut can be credited.
