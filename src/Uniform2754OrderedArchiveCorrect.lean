import Uniform2754ChainRepairRoundSheets
import Uniform2754ChainRepairRoundLink
/-!
UNTESTED (not built by the author).

Piece (50): `Coins.correct 77 (cash E)` from five rounded sheets `a b c d e` and the sheet `E`, using only the archive's own
interval statements.

The archive (`ChainRepairRound*`) checks, for the catalogue banks, that stored sheets bound the fast evaluator:

* `frontLe`: from `Interval (catalogue.fast m) (sheet m) 0 78` for the five masks `m = 0..4`, the profile
  `Y = front a b c d e` satisfies `total (catalogue.back m) i l <= Y i l m` on `i + l <= 77`;
* `goLe`: `total (catalogue.next Y) i l <= catalogue.go Y 1 i l`;
* `convert40`, `convert36`: transfer to `Integers.upper40` and `Integers.upper36`;
* `Integers.twoBills`: `correct 77 (cash E)`.

This module only chains them: `correct_of_archive` takes `keys` (the decidable grid check) and the six interval statements
(`a b c d e` against the fast evaluator at the five masks, `E` against `catalogue.go Y 1`).  Together with
`OrderedDateTwelveSheet.dateTwelveBound_table8_of_sheet` this makes the date-twelve scalar a statement about stored sheets.

No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded

theorem correct_of_archive (keys : Integers.ready) (a b c d e E : Sheet)
    (ha : Interval (catalogue.fast 0) a 0 (77+1)) (hb : Interval (catalogue.fast 1) b 0 (77+1))
    (hc : Interval (catalogue.fast 2) c 0 (77+1)) (hd : Interval (catalogue.fast 3) d 0 (77+1))
    (he : Interval (catalogue.fast 4) e 0 (77+1))
    (hE : Interval (catalogue.go (front a b c d e) 1) E 0 (77+1)) :
    correct 77 (Integers.cash E) := by
  refine Integers.twoBills 77 77 le_rfl (front a b c d e) E keys ?_ ?_
  · exact convert40 _ (fun i l h m hm => frontLe catalogue 77 a b c d e ha hb hc hd he i l h m hm)
  · refine convert36 _ _ (fun i l h => ?_)
    exact (goLe catalogue (front a b c d e) 1 i l).trans (hE.bound h)

#print axioms correct_of_archive

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded
