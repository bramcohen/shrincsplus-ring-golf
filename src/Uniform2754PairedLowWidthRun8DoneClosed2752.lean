import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowProfile17B9OK
import Uniform2754PairedLowProfile17B7OK
import Uniform2754PairedLowWidthRun8B2Closed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1 (opening)
open _root_.Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
private theorem at16 : opening 16 8 8 WidthRun8B2.result ≤ 122076069040553093851 * 16^8 := by decide +kernel
private theorem at32 : opening 32 8 8 WidthRun8B2.result ≤ 28897089601446604082 * 32^8 := by decide +kernel
private theorem at64 : opening 64 8 8 WidthRun8B2.result ≤ 7940904227216025418 * 64^8 := by decide +kernel
theorem replay8 : ReplayBound 8 :=
  mkReplay (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (initOK 8 8 Profile17B9.at10 WidthRun8B10.ok) Profile17B9.checked WidthRun8B9.ok) Profile17B9.at8 WidthRun8B8.ok) Profile17B7.checked WidthRun8B7.ok) Profile17B7.at6 WidthRun8B6.ok) Profile17B7.at5 WidthRun8B5.ok) Profile17B7.at4 WidthRun8B4.ok) Profile17B7.at3 WidthRun8B3.ok) Profile17B7.at2 WidthRun8B2.ok) at16 at32 at64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
