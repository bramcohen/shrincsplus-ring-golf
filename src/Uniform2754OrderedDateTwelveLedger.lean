import Uniform2754ChainRepairLedger
import Uniform2754ChainRepairPairInt
import Uniform2754OrderedDateTwelveRows
/-!
UNTESTED (not built by the author).

Piece (39): the date-twelve obligation from the chain's ledger predicate.

`Coins.correct n E` (`ChainRepairLedger`) says `forall a b, a + b <= n -> table8 a b <= E a b /\ 0 <= E a b`; it is
what `Visits.terminal` proves for the stored archive table `E` (rounded archive of the terminal recurrence).
The date-twelve obligation of the ordered branch only reads `k + h <= 77`, so:

* `dateTwelveBound_of_correct`: `Coins.correct 77 E` and `DateTwelveBound E` give `DateTwelveBound table8`.

* `dateTwelveBound_of_completeEnd`: the same with the concrete archive of `Coins.Integers.completeEnd`
  (`correct n (cash canonical36)` from `keys : ready`, the decidable check `forall k d, k + d < 18 -> gridOK ..`):
  `keys` and `DateTwelveBound (cash canonical36)` give `DateTwelveBound table8`.

So what remains of the date-12 scalar is `DateTwelveBound E` for the retained archive table `E`, i.e. 78 row
bounds (`OrderedDateTwelveRows.dateTwelveBound_of_rows`) on the stored numbers.

Consumer: the overflow debit of the ordered branch.

No `sorry`.
-/
namespace Uniform2754.OrderedAssign

theorem dateTwelveBound_of_correct {E : ℕ → ℕ → ℚ}
    (m : Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.correct 77 E)
    (hb : DateTwelveBound E) :
    DateTwelveBound Short2755.Primary.RootGame.Alias29.Reentry.Partial.table8 :=
  DateTwelveBound.of_cap (fun k h z => (m k h z).1) hb

open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Integers
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Visits

theorem dateTwelveBound_of_completeEnd (keys : Integers.ready)
    (hb : DateTwelveBound (cash canonical36)) :
    DateTwelveBound Short2755.Primary.RootGame.Alias29.Reentry.Partial.table8 :=
  dateTwelveBound_of_correct (completeEnd 77 keys) hb

#print axioms dateTwelveBound_of_correct
#print axioms dateTwelveBound_of_completeEnd

end Uniform2754.OrderedAssign
