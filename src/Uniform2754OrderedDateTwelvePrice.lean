import Uniform2754OrderedDateTwelveLedger
import Uniform2754OrderedDateTwelveCeil
/-!
UNTESTED (not built by the author), and a PRICING module: it exists to measure the whole evaluation.

The four single-row checks that were here were killed at the memory cap, so the cost of evaluating `canonical36` is
measured separately in `OrderedDateTwelveProbe`; build the probes first.  A row check had the shape:

    (sum_{j < 78 - k} canonical36 k j * (77)_(k+j) * 2048^(77-(k+j)) * (77! / j!)) * 2^25
        <=  1 * (Integers.U * k! * 2048^77 * 77!)

which says the row's date-twelve value is at most `2^-25`.  This is true if the forecast holds (the whole sum is
about `1.706e-8` against `2^-25 = 2.98e-8`, and every row is at most the whole sum).  If the evaluation is not
feasible, or a check is false, the build says so; nothing depends on this module.


* `outerPrice`: the WHOLE date-twelve evaluation as one closed comparison (the ceiling form of `OrderedDateTwelveCeil`
  with precision `D = 2^40`): `(sum_{k < 78} rowCeil canonical36 Integers.U 77 (2^40) k) * 2^25 <= 2^40` by `decide +kernel`;
* `dateTwelve_table8`: `DateTwelveBound table8` from `keys : ready` and `outerPrice` (if it builds, the date-12 scalar is
  closed up to the decidable `ready`).

No `sorry`.  
-/
namespace Uniform2754.OrderedAssign
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Integers

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem outerPrice :
    (∑ k ∈ Finset.range 78, rowCeil canonical36 Integers.U 77 (2 ^ 40) k) * 2 ^ 25 ≤ 2 ^ 40 := by
  decide +kernel

theorem dateTwelve_table8 (keys : Integers.ready) :
    DateTwelveBound Short2755.Primary.RootGame.Alias29.Reentry.Partial.table8 :=
  dateTwelveBound_of_completeEnd keys
    (dateTwelveBound_of_ceil canonical36 Integers.U (by unfold Integers.U; positivity) (2 ^ 40) (by positivity) outerPrice)

#print axioms dateTwelve_table8

end Uniform2754.OrderedAssign
