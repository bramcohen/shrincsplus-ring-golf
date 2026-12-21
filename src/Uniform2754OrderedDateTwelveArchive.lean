import Uniform2754OrderedArchiveCorrect
import Uniform2754OrderedDateTwelveSheet
/-!
UNTESTED (not built by the author).

Piece (51): the single date-twelve statement over stored sheets.

`dateTwelveBound_table8_of_archive` chains `OrderedArchiveCorrect.correct_of_archive` (the archive's six interval statements
give `correct 77 (cash E)`) with `OrderedDateTwelveSheet.dateTwelveBound_table8_of_sheet` (one closed comparison on `E` gives
`DateTwelveBound table8`).  Its hypotheses are exactly the data still to be supplied:

* `keys : Integers.ready` (a decidable grid check);
* `ha .. he`, `hE`: the six `Interval` checks of the stored sheets `a b c d e E` against the fast evaluator;
* `outer`: `(sum_{k < 78} rowCeil E U 77 D k) * 2^25 <= D` for a chosen precision `D`.

When the stored sheets exist, the theorem is instantiated and the three kinds of hypothesis are discharged by `decide +kernel`
(`keys`, `outer`) and by the archive's checks (`Interval`).

No `sorry`.
-/
namespace Uniform2754.OrderedAssign
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded

theorem dateTwelveBound_table8_of_archive (keys : Integers.ready) (a b c d e E : Rounded.Sheet)
    (ha : Rounded.Interval (Rounded.catalogue.fast 0) a 0 (77+1)) (hb : Rounded.Interval (Rounded.catalogue.fast 1) b 0 (77+1))
    (hc : Rounded.Interval (Rounded.catalogue.fast 2) c 0 (77+1)) (hd : Rounded.Interval (Rounded.catalogue.fast 3) d 0 (77+1))
    (he : Rounded.Interval (Rounded.catalogue.fast 4) e 0 (77+1))
    (hE : Rounded.Interval (Rounded.catalogue.go (Rounded.front a b c d e) 1) E 0 (77+1))
    (D : ℕ) (hD : 0 < D)
    (outer : (∑ k ∈ Finset.range 78, rowCeil E Integers.U 77 D k) * 2 ^ 25 ≤ D) :
    DateTwelveBound Short2755.Primary.RootGame.Alias29.Reentry.Partial.table8 :=
  dateTwelveBound_table8_of_sheet E (Rounded.correct_of_archive keys a b c d e E ha hb hc hd he hE) D hD outer

#print axioms dateTwelveBound_table8_of_archive

end Uniform2754.OrderedAssign
