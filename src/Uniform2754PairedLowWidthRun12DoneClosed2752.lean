import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowProfile17B9OK
import Uniform2754PairedLowProfile17B7OK
import Uniform2754PairedLowWidthRun12B2Closed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1 (opening)
open _root_.Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
private theorem at16 : opening 16 12 8 WidthRun12B2.result ≤ 3960792428557748586089 * 16^12 := by decide +kernel
private theorem at32 : opening 32 12 8 WidthRun12B2.result ≤ 888650420868822413780 * 32^12 := by decide +kernel
private theorem at64 : opening 64 12 8 WidthRun12B2.result ≤ 235369402269627438661 * 64^12 := by decide +kernel
theorem replay12 : ReplayBound 12 :=
  mkReplay (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (initOK 12 8 Profile17B9.at10 WidthRun12B10.ok) Profile17B9.checked WidthRun12B9.ok) Profile17B9.at8 WidthRun12B8.ok) Profile17B7.checked WidthRun12B7.ok) Profile17B7.at6 WidthRun12B6.ok) Profile17B7.at5 WidthRun12B5.ok) Profile17B7.at4 WidthRun12B4.ok) Profile17B7.at3 WidthRun12B3.ok) Profile17B7.at2 WidthRun12B2.ok) at16 at32 at64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
