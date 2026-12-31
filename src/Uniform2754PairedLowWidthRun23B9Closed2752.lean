import Uniform2754PairedLowWidthRun23B9Rows0To3Check2752
import Uniform2754PairedLowWidthRun23B9Rows3To6Check2752
import Uniform2754PairedLowWidthRun23B9Rows6To9Check2752
import Uniform2754PairedLowWidthRun23B9Rows9To12Check2752
import Uniform2754PairedLowWidthRun23B9Rows12To15Check2752
import Uniform2754PairedLowWidthRun23B9Rows15To18Check2752
import Uniform2754PairedLowWidthRun23B9Rows18To21Check2752
import Uniform2754PairedLowWidthRun23B9Rows21To24Check2752
import Uniform2754PairedLowWidthRun23B9Rows24To27Check2752
import Uniform2754PairedLowWidthRun23B9Rows27To30Check2752
import Uniform2754PairedLowWidthRun23B9Rows30To33Check2752
import Uniform2754PairedLowWidthRun23B9Rows33To36Check2752
import Uniform2754PairedLowWidthRun23B9Rows36To39Check2752
import Uniform2754PairedLowWidthRun23B9Rows39To42Check2752
import Uniform2754PairedLowWidthRun23B9Rows42To45Check2752
import Uniform2754PairedLowWidthRun23B9Rows45To48Check2752
import Uniform2754PairedLowWidthRun23B9Rows48To51Check2752
import Uniform2754PairedLowWidthRun23B9Rows51To54Check2752
import Uniform2754PairedLowWidthRun23B9Rows54To57Check2752
import Uniform2754PairedLowWidthRun23B9Rows57To60Check2752
import Uniform2754PairedLowWidthRun23B9Rows60To63Check2752
import Uniform2754PairedLowWidthRun23B9Rows63To66Check2752
import Uniform2754PairedLowWidthRun23B9Rows66To69Check2752
import Uniform2754PairedLowWidthRun23B9Rows69To72Check2752
import Uniform2754PairedLowWidthRun23B9Rows72To75Check2752
import Uniform2754PairedLowWidthRun23B9Rows75To78Check2752
import Uniform2754PairedLowWidthRun23B9Rows78To81Check2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows0To3 (MaskColumns.rows_join rows3To6 rows6To9)) (MaskColumns.rows_join rows9To12 (MaskColumns.rows_join rows12To15 rows15To18)))
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 3 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join (MaskColumns.rows_join rows18To21 rows21To24) (MaskColumns.rows_join rows24To27 rows27To30)) (MaskColumns.rows_join (MaskColumns.rows_join rows30To33 rows33To36) (MaskColumns.rows_join rows36To39 (MaskColumns.rows_join rows39To42 rows42To45))))
#print axioms fits2
theorem part2 : test raw offers 2 3 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join (MaskColumns.rows_join rows45To48 (MaskColumns.rows_join rows48To51 rows51To54)) (MaskColumns.rows_join rows54To57 (MaskColumns.rows_join rows57To60 rows60To63))) (MaskColumns.rows_join (MaskColumns.rows_join rows63To66 (MaskColumns.rows_join rows66To69 rows69To72)) (MaskColumns.rows_join rows72To75 (MaskColumns.rows_join rows75To78 rows78To81))))
#print axioms fits5
theorem part5 : test raw offers 5 4 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 2
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h2 : x < 5
  · exact MaskColumns.fits_at fits2 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits5 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B9
