# Reprice the late shared bank at shorter significands

Use the compact terminal convention and shared replay of
[LateDirectRateCache](LateDirectRateCache.md). The following
experiment replaces the precision alone. A trade at a fixed
precision changes both fine and pooled codes. Do not sum
savings from multiple choices.

## Local domination

For each positive integer rate v after the indicated mergers
and s stored significand bits, choose the least t≥0 such that
v≤2^(s+1+t). Set

    m=ceil(v/2^t),   code=t·2^s+m.

Decode as in [LateDeltaRates](LateDeltaRates2752.md). At
t=0 the small values are literal. At t>0 the least-shift
condition gives 2^s<m≤2^(s+1). At the right endpoint a carry
into the exponent gives the same decoded value m·2^t. At
all other points the quotient stores t+1 and the low s bits
give m−2^s. Thus the value is at least v and at most
(1+2^(−s))v. This argument only applies after the nonnegative
rates are formed. Zero coefficients stay zero.

One can now use the new rates throughout the shared positive
propagation. Both nested ceilings are monotone and the extra
unit in solve only increases the result. Use the unmodified
terminal price, age flags and choice minimum. For each n from
7 to 28 the first three openings of solve have checkpoint zero,
so no additional rounding of the intermediate page is used.
If H(u,n) is the resulting opening bound, sum
ceil(units(u,n)·H(u,n)) over the 66 openings. The positive
weighted summation in LateDirectPlan uses exactly those units.
Add 16334585 low direct ticks, 89609654 projection ticks and
384789314 incomplete ticks. This alternative receipt needs a
certified inequality at each new opening. If all 66 H satisfy
the installed caps, one may use the original comparison
interface and avoid any change to the balancing argument.

## Replay

    python3 -I -B docs/reduction/scripts/LateMantissaTrials2752.py 9 7 5 4

The generator uses compact after verifying the fourth-row
construction. Each precision tests all 324155 codes for the
ten-bit exponent range and rounding inequality, then computes
the openings and sums on integers and fractions. The failure
column counts comparisons to the old **individual** limits.
The ratio is the largest opening divided by its old limit,
in ppm rounded upward. The sizes count only hexadecimal
digits of the order-two, three-bit predictor in LateDeltaRates. The
last field of the raw total lines instead gives the fixed-width
payload before prediction. SHA-256 of stdout including LF is
`86300b1c4abd838962beb5a67b63657f2aae94685c32b4e231e6946680a0e3fe`.

| s | late ticks | failed | largest ratio ppm | predicted hex digits | extra μG above 1144 |
|---:|---:|---:|---:|---:|---:|
| 9 | 1147549324 | 0 | 997865 | 1077458 | 0 |
| 7 | 1161288097 | 9 | 1018362 | 915399 | 0 |
| 5 | 1219630115 | 36 | 1107354 | 753309 | 19.130 |
| 4 | 1275413681 | 45 | 1199313 | 672293 | 72.330 |

The last column clips negative values to zero and rounds
up to thousandths. For seven bits the new direct subtotal
is 686889129 including the low loads. Thus use
[weightedLateAt](../../src/Uniform2754ChainLateProofDpWeightedClose.lean)
at D=686889129, I=384789314. The room condition holds since
1161288097 ≤ 1199570944. This requires a new weighted proof
of the direct subtotal, replacing the individual comparisons
that failed. For five or four bits the same room condition
fails, requiring a revised cap and balance.

For the census use nine bits, with no need to change the
individual limits. Relative to the lossless predictor alone
the incremental saving is 162088 bytes with no assumed change
in checking seconds. The combined saving including the reader
allowance is 970561 bytes in the shared-bank scenario.
Seven bits would save another 162059 bytes before allowing
for the new proof. The old individual limits are still useful
if proof size or integration time outweigh that saving.
The replay supplies paper targets only. Neither the bank
validator nor the full resource check has been completed.
