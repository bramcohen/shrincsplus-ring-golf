import Uniform2754PairedLowWidthRun26B8Rows0To3Check2752
import Uniform2754PairedLowWidthRun26B8Rows3To6Check2752
import Uniform2754PairedLowWidthRun26B8Rows6To9Check2752
import Uniform2754PairedLowWidthRun26B8Rows9To12Check2752
import Uniform2754PairedLowWidthRun26B8Rows12To15Check2752
import Uniform2754PairedLowWidthRun26B8Rows15To18Check2752
import Uniform2754PairedLowWidthRun26B8Rows18To21Check2752
import Uniform2754PairedLowWidthRun26B8Rows21To24Check2752
import Uniform2754PairedLowWidthRun26B8Rows24To27Check2752
import Uniform2754PairedLowWidthRun26B8Rows27To30Check2752
import Uniform2754PairedLowWidthRun26B8Rows30To33Check2752
import Uniform2754PairedLowWidthRun26B8Rows33To36Check2752
import Uniform2754PairedLowWidthRun26B8Rows36To39Check2752
import Uniform2754PairedLowWidthRun26B8Rows39To42Check2752
import Uniform2754PairedLowWidthRun26B8Rows42To45Check2752
import Uniform2754PairedLowWidthRun26B8Rows45To48Check2752
import Uniform2754PairedLowWidthRun26B8Rows48To51Check2752
import Uniform2754PairedLowWidthRun26B8Rows51To54Check2752
import Uniform2754PairedLowWidthRun26B8Rows54To57Check2752
import Uniform2754PairedLowWidthRun26B8Rows57To60Check2752
import Uniform2754PairedLowWidthRun26B8Rows60To63Check2752
import Uniform2754PairedLowWidthRun26B8Rows63To66Check2752
import Uniform2754PairedLowWidthRun26B8Rows66To69Check2752
import Uniform2754PairedLowWidthRun26B8Rows69To72Check2752
import Uniform2754PairedLowWidthRun26B8Rows72To75Check2752
import Uniform2754PairedLowWidthRun26B8Rows75To78Check2752
import Uniform2754PairedLowWidthRun26B8Rows78To81Check2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B8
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
theorem fits1 : MaskColumns.fitsSlice mask raw 1 2 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows9To12 (MaskColumns.rows_join rows12To15 rows15To18)) (MaskColumns.rows_join rows18To21 (MaskColumns.rows_join rows21To24 rows24To27)))
#print axioms fits1
theorem part1 : test raw offers 1 2 = true :=
  MaskColumns.slice_of_fits fits1 (by decide)
#print axioms part1
theorem fits3 : MaskColumns.fitsSlice mask raw 3 2 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows27To30 (MaskColumns.rows_join rows30To33 rows33To36)) (MaskColumns.rows_join rows36To39 (MaskColumns.rows_join rows39To42 rows42To45)))
#print axioms fits3
theorem part3 : test raw offers 3 2 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join (MaskColumns.rows_join rows45To48 (MaskColumns.rows_join rows48To51 rows51To54)) (MaskColumns.rows_join rows54To57 (MaskColumns.rows_join rows57To60 rows60To63))) (MaskColumns.rows_join (MaskColumns.rows_join rows63To66 (MaskColumns.rows_join rows66To69 rows69To72)) (MaskColumns.rows_join rows72To75 (MaskColumns.rows_join rows75To78 rows78To81))))
#print axioms fits5
theorem part5 : test raw offers 5 4 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 1
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h1 : x < 3
  · exact MaskColumns.fits_at fits1 _ (by omega) (by omega)
  by_cases h3 : x < 5
  · exact MaskColumns.fits_at fits3 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits5 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B8
