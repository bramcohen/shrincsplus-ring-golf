import Uniform2754PairedLowWidthRun26B6Rows0To2Check2752
import Uniform2754PairedLowWidthRun26B6Rows2To5Check2752
import Uniform2754PairedLowWidthRun26B6Rows5To8Check2752
import Uniform2754PairedLowWidthRun26B6Rows8To9Check2752
import Uniform2754PairedLowWidthRun26B6Rows9To11Check2752
import Uniform2754PairedLowWidthRun26B6Rows11To13Check2752
import Uniform2754PairedLowWidthRun26B6Rows13To15Check2752
import Uniform2754PairedLowWidthRun26B6Rows15To18Check2752
import Uniform2754PairedLowWidthRun26B6Rows18To21Check2752
import Uniform2754PairedLowWidthRun26B6Rows21To25Check2752
import Uniform2754PairedLowWidthRun26B6Rows25To30Check2752
import Uniform2754PairedLowWidthRun26B6Rows30To36Check2752
import Uniform2754PairedLowWidthRun26B6Rows36To38Check2752
import Uniform2754PairedLowWidthRun26B6Rows38To40Check2752
import Uniform2754PairedLowWidthRun26B6Rows40To42Check2752
import Uniform2754PairedLowWidthRun26B6Rows42To45Check2752
import Uniform2754PairedLowWidthRun26B6Rows45To49Check2752
import Uniform2754PairedLowWidthRun26B6Rows49To54Check2752
import Uniform2754PairedLowWidthRun26B6Rows54To56Check2752
import Uniform2754PairedLowWidthRun26B6Rows56To59Check2752
import Uniform2754PairedLowWidthRun26B6Rows59To63Check2752
import Uniform2754PairedLowWidthRun26B6Rows63To65Check2752
import Uniform2754PairedLowWidthRun26B6Rows65To70Check2752
import Uniform2754PairedLowWidthRun26B6Rows70To74Check2752
import Uniform2754PairedLowWidthRun26B6Rows74To81Check2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B6
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
private theorem f0 : F mask raw 0 1 :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows0To2 rows2To5) (MaskColumns.rows_join rows5To8 rows8To9))
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 1 :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows9To11 rows11To13) (MaskColumns.rows_join rows13To15 rows15To18))
theorem part1 : test raw offers 1 1 = true := P f1
private theorem f2 : F mask raw 2 2 :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows18To21 rows21To25) (MaskColumns.rows_join rows25To30 rows30To36))
theorem part2 : test raw offers 2 2 = true := P f2
private theorem f4 : F mask raw 4 1 :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows36To38 rows38To40) (MaskColumns.rows_join rows40To42 rows42To45))
theorem part4 : test raw offers 4 1 = true := P f4
private theorem f5 : F mask raw 5 2 :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows45To49 rows49To54) (MaskColumns.rows_join rows54To56 (MaskColumns.rows_join rows56To59 rows59To63)))
theorem part5 : test raw offers 5 2 = true := P f5
private theorem f7 : F mask raw 7 2 :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows63To65 rows65To70) (MaskColumns.rows_join rows70To74 rows74To81))
theorem part7 : test raw offers 7 2 = true := P f7
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 1
  · exact MaskColumns.fits_at f0 _ (by omega) (by omega)
  by_cases h1 : x < 2
  · exact MaskColumns.fits_at f1 _ (by omega) (by omega)
  by_cases h2 : x < 4
  · exact MaskColumns.fits_at f2 _ (by omega) (by omega)
  by_cases h4 : x < 5
  · exact MaskColumns.fits_at f4 _ (by omega) (by omega)
  by_cases h5 : x < 7
  · exact MaskColumns.fits_at f5 _ (by omega) (by omega)
  exact MaskColumns.fits_at f7 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B6
