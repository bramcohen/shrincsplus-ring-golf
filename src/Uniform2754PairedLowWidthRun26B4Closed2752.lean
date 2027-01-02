import Uniform2754PairedLowWidthRun26B4Rows0To2Check2752
import Uniform2754PairedLowWidthRun26B4Rows2To4Check2752
import Uniform2754PairedLowWidthRun26B4Rows4To6Check2752
import Uniform2754PairedLowWidthRun26B4Rows6To9Check2752
import Uniform2754PairedLowWidthRun26B4Rows9To10Check2752
import Uniform2754PairedLowWidthRun26B4Rows10To12Check2752
import Uniform2754PairedLowWidthRun26B4Rows12To14Check2752
import Uniform2754PairedLowWidthRun26B4Rows14To16Check2752
import Uniform2754PairedLowWidthRun26B4Rows16To18Check2752
import Uniform2754PairedLowWidthRun26B4Rows18To20Check2752
import Uniform2754PairedLowWidthRun26B4Rows20To23Check2752
import Uniform2754PairedLowWidthRun26B4Rows23To27Check2752
import Uniform2754PairedLowWidthRun26B4Rows27To31Check2752
import Uniform2754PairedLowWidthRun26B4Rows31To36Check2752
import Uniform2754PairedLowWidthRun26B4Rows36To38Check2752
import Uniform2754PairedLowWidthRun26B4Rows38To40Check2752
import Uniform2754PairedLowWidthRun26B4Rows40To42Check2752
import Uniform2754PairedLowWidthRun26B4Rows42To45Check2752
import Uniform2754PairedLowWidthRun26B4Rows45To47Check2752
import Uniform2754PairedLowWidthRun26B4Rows47To51Check2752
import Uniform2754PairedLowWidthRun26B4Rows51To54Check2752
import Uniform2754PairedLowWidthRun26B4Rows54To56Check2752
import Uniform2754PairedLowWidthRun26B4Rows56To58Check2752
import Uniform2754PairedLowWidthRun26B4Rows58To61Check2752
import Uniform2754PairedLowWidthRun26B4Rows61To63Check2752
import Uniform2754PairedLowWidthRun26B4Rows63To65Check2752
import Uniform2754PairedLowWidthRun26B4Rows65To68Check2752
import Uniform2754PairedLowWidthRun26B4Rows68To72Check2752
import Uniform2754PairedLowWidthRun26B4Rows72To74Check2752
import Uniform2754PairedLowWidthRun26B4Rows74To78Check2752
import Uniform2754PairedLowWidthRun26B4Rows78To81Check2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
private theorem f0 : F mask raw 0 1 :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows0To2 rows2To4) (MaskColumns.rows_join rows4To6 rows6To9))
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 1 :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows9To10 rows10To12) (MaskColumns.rows_join rows12To14 (MaskColumns.rows_join rows14To16 rows16To18)))
theorem part1 : test raw offers 1 1 = true := P f1
private theorem f2 : F mask raw 2 2 :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows18To20 rows20To23) (MaskColumns.rows_join rows23To27 (MaskColumns.rows_join rows27To31 rows31To36)))
theorem part2 : test raw offers 2 2 = true := P f2
private theorem f4 : F mask raw 4 1 :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows36To38 rows38To40) (MaskColumns.rows_join rows40To42 rows42To45))
theorem part4 : test raw offers 4 1 = true := P f4
private theorem f5 : F mask raw 5 1 :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join rows45To47 (MaskColumns.rows_join rows47To51 rows51To54))
theorem part5 : test raw offers 5 1 = true := P f5
private theorem f6 : F mask raw 6 1 :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows54To56 rows56To58) (MaskColumns.rows_join rows58To61 rows61To63))
theorem part6 : test raw offers 6 1 = true := P f6
private theorem f7 : F mask raw 7 1 :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join rows63To65 (MaskColumns.rows_join rows65To68 rows68To72))
theorem part7 : test raw offers 7 1 = true := P f7
private theorem f8 : F mask raw 8 1 :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join rows72To74 (MaskColumns.rows_join rows74To78 rows78To81))
theorem part8 : test raw offers 8 1 = true := P f8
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
  by_cases h5 : x < 6
  · exact MaskColumns.fits_at f5 _ (by omega) (by omega)
  by_cases h6 : x < 7
  · exact MaskColumns.fits_at f6 _ (by omega) (by omega)
  by_cases h7 : x < 8
  · exact MaskColumns.fits_at f7 _ (by omega) (by omega)
  exact MaskColumns.fits_at f8 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B4
