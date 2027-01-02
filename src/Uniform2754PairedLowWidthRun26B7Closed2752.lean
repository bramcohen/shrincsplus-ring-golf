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
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows9To11 rows11To13) (MaskColumns.rows_join rows13To15 rows15To18))
#print axioms fits1
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows18To22 rows22To27) (MaskColumns.rows_join rows27To33 rows33To36))
#print axioms fits2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 2 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows36To38 rows38To40) (MaskColumns.rows_join rows40To43 (MaskColumns.rows_join rows43To47 rows47To54)))
#print axioms fits4
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows54To57 rows57To63) (MaskColumns.rows_join rows63To67 (MaskColumns.rows_join rows67To73 rows73To81)))
#print axioms fits6
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits4 fits6))))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B7
