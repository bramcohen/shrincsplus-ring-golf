import Uniform2754ChainRepairGrids
import Uniform2754OrderedDateTwelveArchive
/-!
UNTESTED (not built by the author).

Piece (52): the `keys` hypothesis of the date-twelve statement is already a theorem, so it disappears.

`ChainRepairGrids` proves `Integers.keys : Integers.ready` (the decidable grid check for the exact sources `mode 8 6` below
index six and the visit sources above, by `Data.exact8` and `Data.allVisit`).  So

* `dateTwelveBound_table8_of_sheets`: `OrderedDateTwelveArchive.dateTwelveBound_table8_of_archive` with `keys` discharged:
  `DateTwelveBound table8` from the six `Interval` checks of the stored sheets `a b c d e E` and the one closed comparison
  `outer` on `E`.

What is left of the date-twelve scalar is the stored sheets, their six interval checks and `outer`.

No `sorry`.
-/
namespace Uniform2754.OrderedAssign
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins

theorem dateTwelveBound_table8_of_sheets (a b c d e E : Rounded.Sheet)
    (ha : Rounded.Interval (Rounded.catalogue.fast 0) a 0 (77+1))
    (hb : Rounded.Interval (Rounded.catalogue.fast 1) b 0 (77+1))
    (hc : Rounded.Interval (Rounded.catalogue.fast 2) c 0 (77+1))
    (hd : Rounded.Interval (Rounded.catalogue.fast 3) d 0 (77+1))
    (he : Rounded.Interval (Rounded.catalogue.fast 4) e 0 (77+1))
    (hE : Rounded.Interval (Rounded.catalogue.go (Rounded.front a b c d e) 1) E 0 (77+1))
    (D : ℕ) (hD : 0 < D)
    (outer : (∑ k ∈ Finset.range 78, rowCeil E Integers.U 77 D k) * 2 ^ 25 ≤ D) :
    DateTwelveBound Short2755.Primary.RootGame.Alias29.Reentry.Partial.table8 :=
  dateTwelveBound_table8_of_archive Integers.keys a b c d e E ha hb hc hd he hE D hD outer

#print axioms dateTwelveBound_table8_of_sheets

end Uniform2754.OrderedAssign
