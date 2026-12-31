import Uniform2754PairedLowWidthRun26B3Rows0To4Check2752
import Uniform2754PairedLowWidthRun26B3Rows4To8Check2752
import Uniform2754PairedLowWidthRun26B3Rows8To11Check2752
import Uniform2754PairedLowWidthRun26B3Rows11To14Check2752
import Uniform2754PairedLowWidthRun26B3Rows14To18Check2752
import Uniform2754PairedLowWidthRun26B3Rows18To22Check2752
import Uniform2754PairedLowWidthRun26B3Rows22To27Check2752
import Uniform2754PairedLowWidthRun26B3Rows27To33Check2752
import Uniform2754PairedLowWidthRun26B3Rows33To36Check2752
import Uniform2754PairedLowWidthRun26B3Rows36To39Check2752
import Uniform2754PairedLowWidthRun26B3Rows39To43Check2752
import Uniform2754PairedLowWidthRun26B3Rows43To47Check2752
import Uniform2754PairedLowWidthRun26B3Rows47To53Check2752
import Uniform2754PairedLowWidthRun26B3Rows53To54Check2752
import Uniform2754PairedLowWidthRun26B3Rows54To58Check2752
import Uniform2754PairedLowWidthRun26B3Rows58To63Check2752
import Uniform2754PairedLowWidthRun26B3Rows63To67Check2752
import Uniform2754PairedLowWidthRun26B3Rows67To72Check2752
import Uniform2754PairedLowWidthRun26B3Rows72To76Check2752
import Uniform2754PairedLowWidthRun26B3Rows76To81Check2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows0To4 rows4To8) (MaskColumns.rows_join rows8To11 (MaskColumns.rows_join rows11To14 rows14To18)))
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows18To22 rows22To27) (MaskColumns.rows_join rows27To33 rows33To36))
#print axioms fits2
theorem part2 : test raw offers 2 2 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 2 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows36To39 rows39To43) (MaskColumns.rows_join rows43To47 (MaskColumns.rows_join rows47To53 rows53To54)))
#print axioms fits4
theorem part4 : test raw offers 4 2 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem fits6 : MaskColumns.fitsSlice mask raw 6 2 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows54To58 rows58To63) (MaskColumns.rows_join rows63To67 rows67To72))
#print axioms fits6
theorem part6 : test raw offers 6 2 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join rows72To76 rows76To81)
#print axioms fits8
theorem part8 : test raw offers 8 1 = true :=
  MaskColumns.slice_of_fits fits8 (by decide)
#print axioms part8
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 2
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h2 : x < 4
  · exact MaskColumns.fits_at fits2 _ (by omega) (by omega)
  by_cases h4 : x < 6
  · exact MaskColumns.fits_at fits4 _ (by omega) (by omega)
  by_cases h6 : x < 8
  · exact MaskColumns.fits_at fits6 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits8 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B3
