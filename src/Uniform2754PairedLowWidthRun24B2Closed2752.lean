import Uniform2754PairedLowWidthRun24B2Rows0To1Check2752
import Uniform2754PairedLowWidthRun24B2Rows1To2Check2752
import Uniform2754PairedLowWidthRun24B2Rows2To3Check2752
import Uniform2754PairedLowWidthRun24B2Rows3To4Check2752
import Uniform2754PairedLowWidthRun24B2Rows4To5Check2752
import Uniform2754PairedLowWidthRun24B2Rows5To6Check2752
import Uniform2754PairedLowWidthRun24B2Rows6To7Check2752
import Uniform2754PairedLowWidthRun24B2Rows7To8Check2752
import Uniform2754PairedLowWidthRun24B2Rows8To9Check2752
import Uniform2754PairedLowWidthRun24B2Rows9To10Check2752
import Uniform2754PairedLowWidthRun24B2Rows10To11Check2752
import Uniform2754PairedLowWidthRun24B2Rows11To12Check2752
import Uniform2754PairedLowWidthRun24B2Rows12To13Check2752
import Uniform2754PairedLowWidthRun24B2Rows13To14Check2752
import Uniform2754PairedLowWidthRun24B2Rows14To15Check2752
import Uniform2754PairedLowWidthRun24B2Rows15To16Check2752
import Uniform2754PairedLowWidthRun24B2Rows16To17Check2752
import Uniform2754PairedLowWidthRun24B2Rows17To18Check2752
import Uniform2754PairedLowWidthRun24B2Rows18To21Check2752
import Uniform2754PairedLowWidthRun24B2Rows21To24Check2752
import Uniform2754PairedLowWidthRun24B2Rows24To27Check2752
import Uniform2754PairedLowWidthRun24B2Rows27To30Check2752
import Uniform2754PairedLowWidthRun24B2Rows30To33Check2752
import Uniform2754PairedLowWidthRun24B2Rows33To36Check2752
import Uniform2754PairedLowWidthRun24B2Rows36To39Check2752
import Uniform2754PairedLowWidthRun24B2Rows39To42Check2752
import Uniform2754PairedLowWidthRun24B2Rows42To45Check2752
import Uniform2754PairedLowWidthRun24B2Rows45To48Check2752
import Uniform2754PairedLowWidthRun24B2Rows48To51Check2752
import Uniform2754PairedLowWidthRun24B2Rows51To54Check2752
import Uniform2754PairedLowWidthRun24B2Rows54To57Check2752
import Uniform2754PairedLowWidthRun24B2Rows57To60Check2752
import Uniform2754PairedLowWidthRun24B2Rows60To63Check2752
import Uniform2754PairedLowWidthRun24B2Rows63To66Check2752
import Uniform2754PairedLowWidthRun24B2Rows66To69Check2752
import Uniform2754PairedLowWidthRun24B2Rows69To72Check2752
import Uniform2754PairedLowWidthRun24B2Rows72To75Check2752
import Uniform2754PairedLowWidthRun24B2Rows75To78Check2752
import Uniform2754PairedLowWidthRun24B2Rows78To81Check2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem fits0 : MaskColumns.fitsSlice mask raw 0 4 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join (MaskColumns.rows_join (MaskColumns.rows_join (MaskColumns.rows_join rows0To1 rows1To2) (MaskColumns.rows_join rows2To3 rows3To4)) (MaskColumns.rows_join (MaskColumns.rows_join rows4To5 rows5To6) (MaskColumns.rows_join rows6To7 (MaskColumns.rows_join rows7To8 rows8To9)))) (MaskColumns.rows_join (MaskColumns.rows_join (MaskColumns.rows_join rows9To10 rows10To11) (MaskColumns.rows_join rows11To12 rows12To13)) (MaskColumns.rows_join (MaskColumns.rows_join rows13To14 rows14To15) (MaskColumns.rows_join rows15To16 (MaskColumns.rows_join rows16To17 rows17To18))))) (MaskColumns.rows_join (MaskColumns.rows_join rows18To21 (MaskColumns.rows_join rows21To24 rows24To27)) (MaskColumns.rows_join rows27To30 (MaskColumns.rows_join rows30To33 rows33To36))))
#print axioms fits0
theorem part0 : test raw offers 0 4 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits4 : MaskColumns.fitsSlice mask raw 4 5 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join (MaskColumns.rows_join rows36To39 (MaskColumns.rows_join rows39To42 rows42To45)) (MaskColumns.rows_join (MaskColumns.rows_join rows45To48 rows48To51) (MaskColumns.rows_join rows51To54 rows54To57))) (MaskColumns.rows_join (MaskColumns.rows_join (MaskColumns.rows_join rows57To60 rows60To63) (MaskColumns.rows_join rows63To66 rows66To69)) (MaskColumns.rows_join (MaskColumns.rows_join rows69To72 rows72To75) (MaskColumns.rows_join rows75To78 rows78To81))))
#print axioms fits4
theorem part4 : test raw offers 4 5 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 4
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits4 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B2
