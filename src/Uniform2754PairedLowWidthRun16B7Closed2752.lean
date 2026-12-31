import Uniform2754PairedLowWidthRun16B7Rows0To3Check2752
import Uniform2754PairedLowWidthRun16B7Rows3To6Check2752
import Uniform2754PairedLowWidthRun16B7Rows6To9Check2752
import Uniform2754PairedLowWidthRun16B7Rows9To12Check2752
import Uniform2754PairedLowWidthRun16B7Rows12To15Check2752
import Uniform2754PairedLowWidthRun16B7Rows15To18Check2752
import Uniform2754PairedLowWidthRun16B7Rows18To21Check2752
import Uniform2754PairedLowWidthRun16B7Rows21To24Check2752
import Uniform2754PairedLowWidthRun16B7Rows24To27Check2752
import Uniform2754PairedLowWidthRun16B7Rows27To30Check2752
import Uniform2754PairedLowWidthRun16B7Rows30To33Check2752
import Uniform2754PairedLowWidthRun16B7Rows33To36Check2752
import Uniform2754PairedLowWidthRun16B7Rows36To39Check2752
import Uniform2754PairedLowWidthRun16B7Rows39To42Check2752
import Uniform2754PairedLowWidthRun16B7Rows42To45Check2752
import Uniform2754PairedLowWidthRun16B7Rows45To48Check2752
import Uniform2754PairedLowWidthRun16B7Rows48To51Check2752
import Uniform2754PairedLowWidthRun16B7Rows51To54Check2752
import Uniform2754PairedLowWidthRun16B7Rows54To57Check2752
import Uniform2754PairedLowWidthRun16B7Rows57To60Check2752
import Uniform2754PairedLowWidthRun16B7Rows60To63Check2752
import Uniform2754PairedLowWidthRun16B7Rows63To66Check2752
import Uniform2754PairedLowWidthRun16B7Rows66To69Check2752
import Uniform2754PairedLowWidthRun16B7Rows69To72Check2752
import Uniform2754PairedLowWidthRun16B7Rows72To75Check2752
import Uniform2754PairedLowWidthRun16B7Rows75To78Check2752
import Uniform2754PairedLowWidthRun16B7Rows78To81Check2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join rows0To3 (MaskColumns.rows_join rows3To6 rows6To9))
#print axioms fits0
theorem part0 : test raw offers 0 1 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 3 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows9To12 (MaskColumns.rows_join rows12To15 rows15To18)) (MaskColumns.rows_join (MaskColumns.rows_join rows18To21 (MaskColumns.rows_join rows21To24 rows24To27)) (MaskColumns.rows_join rows27To30 (MaskColumns.rows_join rows30To33 rows33To36))))
#print axioms fits1
theorem part1 : test raw offers 1 3 = true :=
  MaskColumns.slice_of_fits fits1 (by decide)
#print axioms part1
theorem fits4 : MaskColumns.fitsSlice mask raw 4 5 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join (MaskColumns.rows_join rows36To39 (MaskColumns.rows_join rows39To42 rows42To45)) (MaskColumns.rows_join (MaskColumns.rows_join rows45To48 rows48To51) (MaskColumns.rows_join rows51To54 rows54To57))) (MaskColumns.rows_join (MaskColumns.rows_join (MaskColumns.rows_join rows57To60 rows60To63) (MaskColumns.rows_join rows63To66 rows66To69)) (MaskColumns.rows_join (MaskColumns.rows_join rows69To72 rows72To75) (MaskColumns.rows_join rows75To78 rows78To81))))
#print axioms fits4
theorem part4 : test raw offers 4 5 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 1
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h1 : x < 4
  · exact MaskColumns.fits_at fits1 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits4 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B7
