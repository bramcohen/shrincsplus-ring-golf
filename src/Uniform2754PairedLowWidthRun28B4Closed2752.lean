import Uniform2754PairedLowWidthRun28B4Rows0To1Check2752
import Uniform2754PairedLowWidthRun28B4Rows1To2Check2752
import Uniform2754PairedLowWidthRun28B4Rows2To3Check2752
import Uniform2754PairedLowWidthRun28B4Rows3To4Check2752
import Uniform2754PairedLowWidthRun28B4Rows4To5Check2752
import Uniform2754PairedLowWidthRun28B4Rows5To6Check2752
import Uniform2754PairedLowWidthRun28B4Rows6To7Check2752
import Uniform2754PairedLowWidthRun28B4Rows7To8Check2752
import Uniform2754PairedLowWidthRun28B4Rows8To9Check2752
import Uniform2754PairedLowWidthRun28B4Rows9To10Check2752
import Uniform2754PairedLowWidthRun28B4Rows10To11Check2752
import Uniform2754PairedLowWidthRun28B4Rows11To12Check2752
import Uniform2754PairedLowWidthRun28B4Rows12To13Check2752
import Uniform2754PairedLowWidthRun28B4Rows13To14Check2752
import Uniform2754PairedLowWidthRun28B4Rows14To15Check2752
import Uniform2754PairedLowWidthRun28B4Rows15To16Check2752
import Uniform2754PairedLowWidthRun28B4Rows16To17Check2752
import Uniform2754PairedLowWidthRun28B4Rows17To18Check2752
import Uniform2754PairedLowWidthRun28B4Rows18To21Check2752
import Uniform2754PairedLowWidthRun28B4Rows21To24Check2752
import Uniform2754PairedLowWidthRun28B4Rows24To27Check2752
import Uniform2754PairedLowWidthRun28B4Rows27To30Check2752
import Uniform2754PairedLowWidthRun28B4Rows30To33Check2752
import Uniform2754PairedLowWidthRun28B4Rows33To36Check2752
import Uniform2754PairedLowWidthRun28B4Rows36To39Check2752
import Uniform2754PairedLowWidthRun28B4Rows39To42Check2752
import Uniform2754PairedLowWidthRun28B4Rows42To45Check2752
import Uniform2754PairedLowWidthRun28B4Rows45To48Check2752
import Uniform2754PairedLowWidthRun28B4Rows48To51Check2752
import Uniform2754PairedLowWidthRun28B4Rows51To54Check2752
import Uniform2754PairedLowWidthRun28B4Rows54To57Check2752
import Uniform2754PairedLowWidthRun28B4Rows57To60Check2752
import Uniform2754PairedLowWidthRun28B4Rows60To63Check2752
import Uniform2754PairedLowWidthRun28B4Rows63To66Check2752
import Uniform2754PairedLowWidthRun28B4Rows66To69Check2752
import Uniform2754PairedLowWidthRun28B4Rows69To72Check2752
import Uniform2754PairedLowWidthRun28B4Rows72To75Check2752
import Uniform2754PairedLowWidthRun28B4Rows75To78Check2752
import Uniform2754PairedLowWidthRun28B4Rows78To81Check2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join (MaskColumns.rows_join rows0To1 rows1To2) (MaskColumns.rows_join rows2To3 rows3To4)) (MaskColumns.rows_join (MaskColumns.rows_join rows4To5 rows5To6) (MaskColumns.rows_join rows6To7 (MaskColumns.rows_join rows7To8 rows8To9))))
#print axioms fits0
theorem part0 : test raw offers 0 1 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join (MaskColumns.rows_join rows9To10 rows10To11) (MaskColumns.rows_join rows11To12 rows12To13)) (MaskColumns.rows_join (MaskColumns.rows_join rows13To14 rows14To15) (MaskColumns.rows_join rows15To16 (MaskColumns.rows_join rows16To17 rows17To18))))
#print axioms fits1
theorem part1 : test raw offers 1 1 = true :=
  MaskColumns.slice_of_fits fits1 (by decide)
#print axioms part1
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows18To21 (MaskColumns.rows_join rows21To24 rows24To27)) (MaskColumns.rows_join rows27To30 (MaskColumns.rows_join rows30To33 rows33To36)))
#print axioms fits2
theorem part2 : test raw offers 2 2 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join rows36To39 (MaskColumns.rows_join rows39To42 rows42To45))
#print axioms fits4
theorem part4 : test raw offers 4 1 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem fits5 : MaskColumns.fitsSlice mask raw 5 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join rows45To48 (MaskColumns.rows_join rows48To51 rows51To54))
#print axioms fits5
theorem part5 : test raw offers 5 1 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem fits6 : MaskColumns.fitsSlice mask raw 6 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join rows54To57 (MaskColumns.rows_join rows57To60 rows60To63))
#print axioms fits6
theorem part6 : test raw offers 6 1 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem fits7 : MaskColumns.fitsSlice mask raw 7 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join rows63To66 (MaskColumns.rows_join rows66To69 rows69To72))
#print axioms fits7
theorem part7 : test raw offers 7 1 = true :=
  MaskColumns.slice_of_fits fits7 (by decide)
#print axioms part7
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join rows72To75 (MaskColumns.rows_join rows75To78 rows78To81))
#print axioms fits8
theorem part8 : test raw offers 8 1 = true :=
  MaskColumns.slice_of_fits fits8 (by decide)
#print axioms part8
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 1
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h1 : x < 2
  · exact MaskColumns.fits_at fits1 _ (by omega) (by omega)
  by_cases h2 : x < 4
  · exact MaskColumns.fits_at fits2 _ (by omega) (by omega)
  by_cases h4 : x < 5
  · exact MaskColumns.fits_at fits4 _ (by omega) (by omega)
  by_cases h5 : x < 6
  · exact MaskColumns.fits_at fits5 _ (by omega) (by omega)
  by_cases h6 : x < 7
  · exact MaskColumns.fits_at fits6 _ (by omega) (by omega)
  by_cases h7 : x < 8
  · exact MaskColumns.fits_at fits7 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits8 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B4
