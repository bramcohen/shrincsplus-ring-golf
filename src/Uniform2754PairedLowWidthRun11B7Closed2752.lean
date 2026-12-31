import Uniform2754PairedLowWidthRun11B7Rows0To3Check2752
import Uniform2754PairedLowWidthRun11B7Rows3To6Check2752
import Uniform2754PairedLowWidthRun11B7Rows6To9Check2752
import Uniform2754PairedLowWidthRun11B7Rows9To12Check2752
import Uniform2754PairedLowWidthRun11B7Rows12To15Check2752
import Uniform2754PairedLowWidthRun11B7Rows15To18Check2752
import Uniform2754PairedLowWidthRun11B7Rows18To21Check2752
import Uniform2754PairedLowWidthRun11B7Rows21To24Check2752
import Uniform2754PairedLowWidthRun11B7Rows24To27Check2752
import Uniform2754PairedLowWidthRun11B7Rows27To30Check2752
import Uniform2754PairedLowWidthRun11B7Rows30To33Check2752
import Uniform2754PairedLowWidthRun11B7Rows33To36Check2752
import Uniform2754PairedLowWidthRun11B7Rows36To39Check2752
import Uniform2754PairedLowWidthRun11B7Rows39To42Check2752
import Uniform2754PairedLowWidthRun11B7Rows42To45Check2752
import Uniform2754PairedLowWidthRun11B7Rows45To48Check2752
import Uniform2754PairedLowWidthRun11B7Rows48To51Check2752
import Uniform2754PairedLowWidthRun11B7Rows51To54Check2752
import Uniform2754PairedLowWidthRun11B7Rows54To57Check2752
import Uniform2754PairedLowWidthRun11B7Rows57To60Check2752
import Uniform2754PairedLowWidthRun11B7Rows60To63Check2752
import Uniform2754PairedLowWidthRun11B7Rows63To66Check2752
import Uniform2754PairedLowWidthRun11B7Rows66To69Check2752
import Uniform2754PairedLowWidthRun11B7Rows69To72Check2752
import Uniform2754PairedLowWidthRun11B7Rows72To75Check2752
import Uniform2754PairedLowWidthRun11B7Rows75To78Check2752
import Uniform2754PairedLowWidthRun11B7Rows78To81Check2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem fits0 : MaskColumns.fitsSlice mask raw 0 3 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join (MaskColumns.rows_join rows0To3 (MaskColumns.rows_join rows3To6 rows6To9)) (MaskColumns.rows_join rows9To12 (MaskColumns.rows_join rows12To15 rows15To18))) (MaskColumns.rows_join rows18To21 (MaskColumns.rows_join rows21To24 rows24To27)))
#print axioms fits0
theorem part0 : test raw offers 0 3 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits3 : MaskColumns.fitsSlice mask raw 3 6 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join (MaskColumns.rows_join (MaskColumns.rows_join rows27To30 rows30To33) (MaskColumns.rows_join rows33To36 rows36To39)) (MaskColumns.rows_join (MaskColumns.rows_join rows39To42 rows42To45) (MaskColumns.rows_join rows45To48 (MaskColumns.rows_join rows48To51 rows51To54)))) (MaskColumns.rows_join (MaskColumns.rows_join (MaskColumns.rows_join rows54To57 rows57To60) (MaskColumns.rows_join rows60To63 rows63To66)) (MaskColumns.rows_join (MaskColumns.rows_join rows66To69 rows69To72) (MaskColumns.rows_join rows72To75 (MaskColumns.rows_join rows75To78 rows78To81)))))
#print axioms fits3
theorem part3 : test raw offers 3 6 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 3
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits3 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B7
