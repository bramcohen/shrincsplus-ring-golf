import Uniform2754OrderedDateTwelveLedger
import Uniform2754OrderedDateTwelveCeil
/-!
UNTESTED (not built by the author).

Piece (49): the date-twelve scalar from ANY stored ceiling sheet `X`, so the evaluation never touches `canonical36`.

Primary's answer: there is no memoized `canonical36`, but the rounded archive of `ChainRepairRound*` proves, through
`RoundLink.convert40` and `convert36` and `Integers.twoBills`, that a stored sheet `X` (rounded, `read42`-style: a 42-bit
significand and a shift, so its numerals are tiny) satisfies `Coins.correct n (cash X)`.  This module takes that as a
hypothesis and does the rest:

* `dateTwelveBound_table8_of_sheet`: from `m : Coins.correct 77 (cash X)` and the ONE closed comparison
  `(sum_{k < 78} rowCeil X U 77 D k) * 2^25 <= D` (`OrderedDateTwelveCeil`), `DateTwelveBound table8`.

The comparison is then a Nat evaluation on the stored sheet `X` (small rounded values) and needs neither `canonical36` nor
`keys`.  `keys` and the archive proof enter only through `m`.

Consumer: `OrderedDateTwelveCeil.dateTwelveBound_of_ceil` and `OrderedDateTwelveLedger.dateTwelveBound_of_correct`.

No `sorry`.
-/
namespace Uniform2754.OrderedAssign
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Integers

theorem dateTwelveBound_table8_of_sheet (X : Sheet) (m : Coins.correct 77 (cash X)) (D : ℕ) (hD : 0 < D)
    (outer : (∑ k ∈ Finset.range 78, rowCeil X Integers.U 77 D k) * 2 ^ 25 ≤ D) :
    DateTwelveBound Short2755.Primary.RootGame.Alias29.Reentry.Partial.table8 :=
  dateTwelveBound_of_correct m
    (dateTwelveBound_of_ceil X Integers.U (by unfold Integers.U; positivity) D hD outer)

#print axioms dateTwelveBound_table8_of_sheet

end Uniform2754.OrderedAssign
