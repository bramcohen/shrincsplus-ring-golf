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
open MaskColumns (F)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
private theorem f0 : F mask raw 0 2 :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows0To4 rows4To8) (MaskColumns.rows_join rows8To11 (MaskColumns.rows_join rows11To14 rows14To18)))
private theorem f2 : F mask raw 2 2 :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows18To22 rows22To27) (MaskColumns.rows_join rows27To33 rows33To36))
private theorem f4 : F mask raw 4 2 :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows36To39 rows39To43) (MaskColumns.rows_join rows43To47 (MaskColumns.rows_join rows47To53 rows53To54)))
private theorem f6 : F mask raw 6 2 :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join (MaskColumns.rows_join rows54To58 rows58To63) (MaskColumns.rows_join rows63To67 rows67To72))
private theorem f8 : F mask raw 8 1 :=
  MaskColumns.slice_of_rows (MaskColumns.rows_join rows72To76 rows76To81)
theorem ok : Ok 26 mask raw := ok_of_wide broadOK (M (M (M (M f0 f2) f4) f6) f8)
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B3
