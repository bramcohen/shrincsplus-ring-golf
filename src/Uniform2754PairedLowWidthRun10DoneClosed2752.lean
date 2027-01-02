import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowProfile17B9OK
import Uniform2754PairedLowProfile17B7OK
import Uniform2754PairedLowWidthRun10B2Closed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1 (opening)
open _root_.Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
private theorem at16 : opening 16 10 8 WidthRun10B2.result ≤ 798928108565505094816 * 16^10 := by decide +kernel
private theorem at32 : opening 32 10 8 WidthRun10B2.result ≤ 183674002159383198847 * 32^10 := by decide +kernel
private theorem at64 : opening 64 10 8 WidthRun10B2.result ≤ 49395776325706295306 * 64^10 := by decide +kernel
theorem replay10 : ReplayBound 10 :=
  mkReplay (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (initOK 10 8 Profile17B9.at10 WidthRun10B10.ok) Profile17B9.checked WidthRun10B9.ok) Profile17B9.at8 WidthRun10B8.ok) Profile17B7.checked WidthRun10B7.ok) Profile17B7.at6 WidthRun10B6.ok) Profile17B7.at5 WidthRun10B5.ok) Profile17B7.at4 WidthRun10B4.ok) Profile17B7.at3 WidthRun10B3.ok) Profile17B7.at2 WidthRun10B2.ok) at16 at32 at64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
