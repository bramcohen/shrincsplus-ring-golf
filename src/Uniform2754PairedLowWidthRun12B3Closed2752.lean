import Uniform2754PairedLowWidthRun12B3Rows0To1Check2752
import Uniform2754PairedLowWidthRun12B3Rows1To2Check2752
import Uniform2754PairedLowWidthRun12B3Rows2To3Check2752
import Uniform2754PairedLowWidthRun12B3Rows3To4Check2752
import Uniform2754PairedLowWidthRun12B3Rows4To5Check2752
import Uniform2754PairedLowWidthRun12B3Rows5To6Check2752
import Uniform2754PairedLowWidthRun12B3Rows6To7Check2752
import Uniform2754PairedLowWidthRun12B3Rows7To8Check2752
import Uniform2754PairedLowWidthRun12B3Rows8To9Check2752
import Uniform2754PairedLowWidthRun12B3Rows9To10Check2752
import Uniform2754PairedLowWidthRun12B3Rows10To11Check2752
import Uniform2754PairedLowWidthRun12B3Rows11To12Check2752
import Uniform2754PairedLowWidthRun12B3Rows12To13Check2752
import Uniform2754PairedLowWidthRun12B3Rows13To14Check2752
import Uniform2754PairedLowWidthRun12B3Rows14To15Check2752
import Uniform2754PairedLowWidthRun12B3Rows15To16Check2752
import Uniform2754PairedLowWidthRun12B3Rows16To17Check2752
import Uniform2754PairedLowWidthRun12B3Rows17To18Check2752
import Uniform2754PairedLowWidthRun12B3Rows18To21Check2752
import Uniform2754PairedLowWidthRun12B3Rows21To24Check2752
import Uniform2754PairedLowWidthRun12B3Rows24To27Check2752
import Uniform2754PairedLowWidthRun12B3Rows27To30Check2752
import Uniform2754PairedLowWidthRun12B3Rows30To33Check2752
import Uniform2754PairedLowWidthRun12B3Rows33To36Check2752
import Uniform2754PairedLowWidthRun12B3Rows36To39Check2752
import Uniform2754PairedLowWidthRun12B3Rows39To42Check2752
import Uniform2754PairedLowWidthRun12B3Rows42To45Check2752
import Uniform2754PairedLowWidthRun12B3Rows45To48Check2752
import Uniform2754PairedLowWidthRun12B3Rows48To51Check2752
import Uniform2754PairedLowWidthRun12B3Rows51To54Check2752
import Uniform2754PairedLowWidthRun12B3Rows54To57Check2752
import Uniform2754PairedLowWidthRun12B3Rows57To60Check2752
import Uniform2754PairedLowWidthRun12B3Rows60To63Check2752
import Uniform2754PairedLowWidthRun12B3Rows63To66Check2752
import Uniform2754PairedLowWidthRun12B3Rows66To69Check2752
import Uniform2754PairedLowWidthRun12B3Rows69To72Check2752
import Uniform2754PairedLowWidthRun12B3Rows72To75Check2752
import Uniform2754PairedLowWidthRun12B3Rows75To78Check2752
import Uniform2754PairedLowWidthRun12B3Rows78To81Check2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem fits0 : MaskColumns.fitsSlice mask raw 0 3 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join (MaskColumns.rows_join (MaskColumns.rows_join (MaskColumns.rows_join rows0To1 rows1To2) (MaskColumns.rows_join rows2To3 rows3To4)) (MaskColumns.rows_join (MaskColumns.rows_join rows4To5 rows5To6) (MaskColumns.rows_join rows6To7 (MaskColumns.rows_join rows7To8 rows8To9)))) (MaskColumns.rows_join (MaskColumns.rows_join (MaskColumns.rows_join rows9To10 rows10To11) (MaskColumns.rows_join rows11To12 rows12To13)) (MaskColumns.rows_join (MaskColumns.rows_join rows13To14 rows14To15) (MaskColumns.rows_join rows15To16 (MaskColumns.rows_join rows16To17 rows17To18))))) (MaskColumns.rows_join rows18To21 (MaskColumns.rows_join rows21To24 rows24To27)))
#print axioms fits0
theorem part0 : test raw offers 0 3 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits3 : MaskColumns.fitsSlice mask raw 3 4 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join (MaskColumns.rows_join rows27To30 (MaskColumns.rows_join rows30To33 rows33To36)) (MaskColumns.rows_join rows36To39 (MaskColumns.rows_join rows39To42 rows42To45))) (MaskColumns.rows_join (MaskColumns.rows_join rows45To48 (MaskColumns.rows_join rows48To51 rows51To54)) (MaskColumns.rows_join rows54To57 (MaskColumns.rows_join rows57To60 rows60To63))))
#print axioms fits3
theorem part3 : test raw offers 3 4 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem fits7 : MaskColumns.fitsSlice mask raw 7 2 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows63To66 (MaskColumns.rows_join rows66To69 rows69To72)) (MaskColumns.rows_join rows72To75 (MaskColumns.rows_join rows75To78 rows78To81)))
#print axioms fits7
theorem part7 : test raw offers 7 2 = true :=
  MaskColumns.slice_of_fits fits7 (by decide)
#print axioms part7
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 3
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h3 : x < 7
  · exact MaskColumns.fits_at fits3 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits7 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B3
