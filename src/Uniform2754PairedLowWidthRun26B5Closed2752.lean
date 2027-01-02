import Uniform2754PairedLowWidthRun26B5Rows0To2Check2752
import Uniform2754PairedLowWidthRun26B5Rows2To4Check2752
import Uniform2754PairedLowWidthRun26B5Rows4To6Check2752
import Uniform2754PairedLowWidthRun26B5Rows6To9Check2752
import Uniform2754PairedLowWidthRun26B5Rows9To11Check2752
import Uniform2754PairedLowWidthRun26B5Rows11To13Check2752
import Uniform2754PairedLowWidthRun26B5Rows13To15Check2752
import Uniform2754PairedLowWidthRun26B5Rows15To17Check2752
import Uniform2754PairedLowWidthRun26B5Rows17To18Check2752
import Uniform2754PairedLowWidthRun26B5Rows18To20Check2752
import Uniform2754PairedLowWidthRun26B5Rows20To23Check2752
import Uniform2754PairedLowWidthRun26B5Rows23To27Check2752
import Uniform2754PairedLowWidthRun26B5Rows27To32Check2752
import Uniform2754PairedLowWidthRun26B5Rows32To36Check2752
import Uniform2754PairedLowWidthRun26B5Rows36To38Check2752
import Uniform2754PairedLowWidthRun26B5Rows38To40Check2752
import Uniform2754PairedLowWidthRun26B5Rows40To42Check2752
import Uniform2754PairedLowWidthRun26B5Rows42To44Check2752
import Uniform2754PairedLowWidthRun26B5Rows44To45Check2752
import Uniform2754PairedLowWidthRun26B5Rows45To48Check2752
import Uniform2754PairedLowWidthRun26B5Rows48To52Check2752
import Uniform2754PairedLowWidthRun26B5Rows52To54Check2752
import Uniform2754PairedLowWidthRun26B5Rows54To56Check2752
import Uniform2754PairedLowWidthRun26B5Rows56To59Check2752
import Uniform2754PairedLowWidthRun26B5Rows59To62Check2752
import Uniform2754PairedLowWidthRun26B5Rows62To63Check2752
import Uniform2754PairedLowWidthRun26B5Rows63To65Check2752
import Uniform2754PairedLowWidthRun26B5Rows65To68Check2752
import Uniform2754PairedLowWidthRun26B5Rows68To72Check2752
import Uniform2754PairedLowWidthRun26B5Rows72To74Check2752
import Uniform2754PairedLowWidthRun26B5Rows74To78Check2752
import Uniform2754PairedLowWidthRun26B5Rows78To81Check2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows0To2 rows2To4) (MaskColumns.rows_join rows4To6 rows6To9))
#print axioms fits0
theorem part0 : test raw offers 0 1 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows9To11 rows11To13) (MaskColumns.rows_join rows13To15 (MaskColumns.rows_join rows15To17 rows17To18)))
#print axioms fits1
theorem part1 : test raw offers 1 1 = true :=
  MaskColumns.slice_of_fits fits1 (by decide)
#print axioms part1
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows18To20 rows20To23) (MaskColumns.rows_join rows23To27 (MaskColumns.rows_join rows27To32 rows32To36)))
#print axioms fits2
theorem part2 : test raw offers 2 2 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows36To38 rows38To40) (MaskColumns.rows_join rows40To42 (MaskColumns.rows_join rows42To44 rows44To45)))
#print axioms fits4
theorem part4 : test raw offers 4 1 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem fits5 : MaskColumns.fitsSlice mask raw 5 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join rows45To48 (MaskColumns.rows_join rows48To52 rows52To54))
#print axioms fits5
theorem part5 : test raw offers 5 1 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem fits6 : MaskColumns.fitsSlice mask raw 6 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows54To56 rows56To59) (MaskColumns.rows_join rows59To62 rows62To63))
#print axioms fits6
theorem part6 : test raw offers 6 1 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem fits7 : MaskColumns.fitsSlice mask raw 7 2 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows63To65 (MaskColumns.rows_join rows65To68 rows68To72)) (MaskColumns.rows_join rows72To74 (MaskColumns.rows_join rows74To78 rows78To81)))
#print axioms fits7
theorem part7 : test raw offers 7 2 = true :=
  MaskColumns.slice_of_fits fits7 (by decide)
#print axioms part7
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
  exact MaskColumns.fits_at fits7 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B5
