# Directed rounding for history intervals

The 116-parameter integer replay produced all 268 long and short interval coefficients. Relative differences from the earlier printed estimates range from −4.42 × 10⁻¹³ to +2.24 × 10⁻¹³. Substituting those values into the existing numerical pricing script reproduced all 129 final rows byte for byte, including the sum of 501,754,277 ticks.

Choose the tilt as an integer over 2^80. Its value is free. After that choice the interval calculation uses integers, with every product or quotient rounded upward. Integer powers use repeated squaring. Use the existing Lean w2 and w4 tables, and 2^i−1 for degree five and above. The function v/(1+pv) is increasing at nonnegative v and p, so use the same upper v in both places. A tile price has 80 fractional bits. A cumulative row has 448 fractional bits. The product sum of the two sides has 896 fractional bits. The [integer log](Uniform2754ChainRepairInteger.csv) records all three inputs needed to reconstruct the quotient, as well as the maximum bit lengths.

The largest observed weight used 84 bits and the largest predecessor sum 484 bits. Even a cross-product of those maxima with bias 2^80−1 fits in 576 bits. The standalone replay uses checked integers and no packed lanes. This sizing check does not certify the packed evaluator.

Lean checks [the reduced set of positions](Uniform2754ChainRepairRelativeRates.lean) and [rounding implications](Uniform2754ChainRepairRelativeRound.lean). The generator has not been verified by Lean. It still needs checks of the actual rates and powers, complete group coverage, and the packed recurrence. The subsequent forecasting script retains floating-point operations including the tilt adjustment. Agreement on integer tick outputs is a consistency check.

From the math directory, with Boost headers installed and a fresh output path, use the smaller Fold archive as the reference.

```sh
clang++ -std=c++17 -O3 -I/opt/homebrew/include Uniform2754ChainRepairInteger.cpp -o /tmp/intervals
python3 -B Uniform2754ChainRepairInteger.py /tmp/intGrid /tmp/sharedGrid /tmp/intervals
python3 -B Uniform2754ChainRepairFoldPrice.py /tmp/intGrid /tmp/ageMix/lossfull /tmp/intCost
cmp /tmp/intCost/menuvisit5_28_32_36_40.csv Uniform2754ChainRepairFoldRows.csv
python3 -B Uniform2754ChainRepairJointPlan.py
```

[Joint.applied](Uniform2754ChainRepairJointPlan.lean) uses the smaller partial table and the alternative complete history budget. It requires the physical price bounds and an aggregate comparison. The final 1,531.754331 μG ceiling includes the reserve. It remains conditional.
