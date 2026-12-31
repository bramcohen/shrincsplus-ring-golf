# Late field from the computed bank

Use the namespace of Uniform2752LatePort and open Uniform2754.LateProduct.
The numeric adjustment below accounts for the projection term omitted
from the first slack estimate. See the corrected LateFormula2752.

```lean
def FormulaRows : Prop :=
  ∀ n u c, Width u → 7 ≤ n → n ≤ 28 → c < 2 →
    Fast.RowChecks Fast.formulaBank n u c

theorem incompleteFormula (rows : FormulaRows) :
    Late.Rows.pooled Late.incomplete ≤ 384789314

theorem lateFormula (rows : FormulaRows) : lateSum ≤ 1144
```

Apply SeriesChecks.ofRows with Fast.formulaValid separately at each
load, width and day, then weightedIncomplete_of_series. Split off the
direct proof at lateDirect2752 in Uniform2752LatePort so this path has
no dependency on IncompleteClosed. Apply weightedLateAt with direct
723609753, projection 89609654 and incomplete 384789314. The integer
sum is 1198008721 ≤ 1199570944. Finish by batched_late_le_cap.

## Executable checks

Use the two following pilots in Uniform2754.LateProduct.Fast. They
are separate feasibility tests, with no inference about the other
rows. The first is the first active load, narrow width and first day
in the initial block. For the second use the signed integer expression
from generators/late_product/rates.py, pieces(64,2,0,1,t) for t = 1,2.
Evaluate at radix X = 2^544, using center exponent 14, both lane
degrees seven reduced by the respective reservations, and their
falling factors. Sum the tagged coefficients at degree five. The
ceiling of that count times 2^304 over 4·(16·1445)^29 equals the
number below. Its position is 7·116 + 115 − (4·5+3) = 904. Independent
integer evaluation matched the old proposal at this position.

```lean
theorem firstPilot : firstOK (zero formulaBank) 7 16 0 0 = true

theorem centerPilot : formulaDigit 64 2 14 14 false 904 =
    68481214782405435013672331532017143681463306702889702344426323445961075074873112146708588644188126944
```
