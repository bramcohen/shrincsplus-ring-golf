import Uniform2754PairedLowWidthRun26B7Rows0To2Check2752
import Uniform2754PairedLowWidthRun26B7Rows2To5Check2752
import Uniform2754PairedLowWidthRun26B7Rows5To9Check2752
import Uniform2754PairedLowWidthRun26B7Rows9To11Check2752
import Uniform2754PairedLowWidthRun26B7Rows11To13Check2752
import Uniform2754PairedLowWidthRun26B7Rows13To15Check2752
import Uniform2754PairedLowWidthRun26B7Rows15To18Check2752
import Uniform2754PairedLowWidthRun26B7Rows18To22Check2752
import Uniform2754PairedLowWidthRun26B7Rows22To27Check2752
import Uniform2754PairedLowWidthRun26B7Rows27To33Check2752
import Uniform2754PairedLowWidthRun26B7Rows33To36Check2752
import Uniform2754PairedLowWidthRun26B7Rows36To38Check2752
import Uniform2754PairedLowWidthRun26B7Rows38To40Check2752
import Uniform2754PairedLowWidthRun26B7Rows40To43Check2752
import Uniform2754PairedLowWidthRun26B7Rows43To47Check2752
import Uniform2754PairedLowWidthRun26B7Rows47To54Check2752
import Uniform2754PairedLowWidthRun26B7Rows54To57Check2752
import Uniform2754PairedLowWidthRun26B7Rows57To63Check2752
import Uniform2754PairedLowWidthRun26B7Rows63To67Check2752
import Uniform2754PairedLowWidthRun26B7Rows67To73Check2752
import Uniform2754PairedLowWidthRun26B7Rows73To81Check2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join rows0To2 (MaskColumns.rows_join rows2To5 rows5To9))
#print axioms fits0
theorem part0 : test raw offers 0 1 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows9To11 rows11To13) (MaskColumns.rows_join rows13To15 rows15To18))
#print axioms fits1
theorem part1 : test raw offers 1 1 = true :=
  MaskColumns.slice_of_fits fits1 (by decide)
#print axioms part1
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows18To22 rows22To27) (MaskColumns.rows_join rows27To33 rows33To36))
#print axioms fits2
theorem part2 : test raw offers 2 2 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 2 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows36To38 rows38To40) (MaskColumns.rows_join rows40To43 (MaskColumns.rows_join rows43To47 rows47To54)))
#print axioms fits4
theorem part4 : test raw offers 4 2 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows54To57 rows57To63) (MaskColumns.rows_join rows63To67 (MaskColumns.rows_join rows67To73 rows73To81)))
#print axioms fits6
theorem part6 : test raw offers 6 3 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 1
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h1 : x < 2
  · exact MaskColumns.fits_at fits1 _ (by omega) (by omega)
  by_cases h2 : x < 4
  · exact MaskColumns.fits_at fits2 _ (by omega) (by omega)
  by_cases h4 : x < 6
  · exact MaskColumns.fits_at fits4 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits6 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B7
