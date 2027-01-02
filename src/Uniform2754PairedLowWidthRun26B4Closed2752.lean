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
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows0To2 rows2To4) (MaskColumns.rows_join rows4To6 rows6To9))
#print axioms fits0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows9To10 rows10To12) (MaskColumns.rows_join rows12To14 (MaskColumns.rows_join rows14To16 rows16To18)))
#print axioms fits1
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows18To20 rows20To23) (MaskColumns.rows_join rows23To27 (MaskColumns.rows_join rows27To31 rows31To36)))
#print axioms fits2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows36To38 rows38To40) (MaskColumns.rows_join rows40To42 rows42To45))
#print axioms fits4
theorem fits5 : MaskColumns.fitsSlice mask raw 5 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join rows45To47 (MaskColumns.rows_join rows47To51 rows51To54))
#print axioms fits5
theorem fits6 : MaskColumns.fitsSlice mask raw 6 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows54To56 rows56To58) (MaskColumns.rows_join rows58To61 rows61To63))
#print axioms fits6
theorem fits7 : MaskColumns.fitsSlice mask raw 7 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join rows63To65 (MaskColumns.rows_join rows65To68 rows68To72))
#print axioms fits7
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join rows72To74 (MaskColumns.rows_join rows74To78 rows78To81))
#print axioms fits8
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits4 (MaskColumns.appendFits fits5 (MaskColumns.appendFits fits6 (MaskColumns.appendFits fits7 fits8)))))))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B4
