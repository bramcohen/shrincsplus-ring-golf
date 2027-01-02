import Uniform2754PairedLowWidthRun26B2Rows0To9Check2752
import Uniform2754PairedLowWidthRun26B2Rows9To18Check2752
import Uniform2754PairedLowWidthRun26B2Rows18To27Check2752
import Uniform2754PairedLowWidthRun26B2Rows27To36Check2752
import Uniform2754PairedLowWidthRun26B2Rows36To45Check2752
import Uniform2754PairedLowWidthRun26B2Rows45To54Check2752
import Uniform2754PairedLowWidthRun26B2Rows54To63Check2752
import Uniform2754PairedLowWidthRun26B2Rows63To72Check2752
import Uniform2754PairedLowWidthRun26B2Rows72To81Check2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem fits0 : MaskColumns.fitsSlice mask raw 0 4 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows0To9 rows9To18) (MaskColumns.rows_join rows18To27 rows27To36))
#print axioms fits0
theorem fits4 : MaskColumns.fitsSlice mask raw 4 5 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows36To45 rows45To54) (MaskColumns.rows_join rows54To63 (MaskColumns.rows_join rows63To72 rows72To81)))
#print axioms fits4
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits4)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B2
