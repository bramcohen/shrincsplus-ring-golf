import Uniform2754PairedLowWidthRun23B6Rows0To3Check2752
import Uniform2754PairedLowWidthRun23B6Rows3To6Check2752
import Uniform2754PairedLowWidthRun23B6Rows6To9Check2752
import Uniform2754PairedLowWidthRun23B6Rows9To12Check2752
import Uniform2754PairedLowWidthRun23B6Rows12To15Check2752
import Uniform2754PairedLowWidthRun23B6Rows15To18Check2752
import Uniform2754PairedLowWidthRun23B6Rows18To21Check2752
import Uniform2754PairedLowWidthRun23B6Rows21To24Check2752
import Uniform2754PairedLowWidthRun23B6Rows24To27Check2752
import Uniform2754PairedLowWidthRun23B6Rows27To30Check2752
import Uniform2754PairedLowWidthRun23B6Rows30To33Check2752
import Uniform2754PairedLowWidthRun23B6Rows33To36Check2752
import Uniform2754PairedLowWidthRun23B6Rows36To39Check2752
import Uniform2754PairedLowWidthRun23B6Rows39To42Check2752
import Uniform2754PairedLowWidthRun23B6Rows42To45Check2752
import Uniform2754PairedLowWidthRun23B6Rows45To48Check2752
import Uniform2754PairedLowWidthRun23B6Rows48To51Check2752
import Uniform2754PairedLowWidthRun23B6Rows51To54Check2752
import Uniform2754PairedLowWidthRun23B6Rows54To57Check2752
import Uniform2754PairedLowWidthRun23B6Rows57To60Check2752
import Uniform2754PairedLowWidthRun23B6Rows60To63Check2752
import Uniform2754PairedLowWidthRun23B6Rows63To66Check2752
import Uniform2754PairedLowWidthRun23B6Rows66To69Check2752
import Uniform2754PairedLowWidthRun23B6Rows69To72Check2752
import Uniform2754PairedLowWidthRun23B6Rows72To75Check2752
import Uniform2754PairedLowWidthRun23B6Rows75To78Check2752
import Uniform2754PairedLowWidthRun23B6Rows78To81Check2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B6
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
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join rows9To12 (MaskColumns.rows_join rows12To15 rows15To18))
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
theorem fits4 : MaskColumns.fitsSlice mask raw 4 2 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows36To39 (MaskColumns.rows_join rows39To42 rows42To45)) (MaskColumns.rows_join rows45To48 (MaskColumns.rows_join rows48To51 rows51To54)))
#print axioms fits4
theorem part4 : test raw offers 4 2 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem fits6 : MaskColumns.fitsSlice mask raw 6 2 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows54To57 (MaskColumns.rows_join rows57To60 rows60To63)) (MaskColumns.rows_join rows63To66 (MaskColumns.rows_join rows66To69 rows69To72)))
#print axioms fits6
theorem part6 : test raw offers 6 2 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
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
  by_cases h4 : x < 6
  · exact MaskColumns.fits_at fits4 _ (by omega) (by omega)
  by_cases h6 : x < 8
  · exact MaskColumns.fits_at fits6 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits8 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B6
