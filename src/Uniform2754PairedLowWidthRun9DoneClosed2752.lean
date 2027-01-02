import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowProfile17B9OK
import Uniform2754PairedLowProfile17B7OK
import Uniform2754PairedLowWidthRun9B2Closed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1 (opening)
open _root_.Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
private theorem at16 : opening 16 9 8 WidthRun9B2.result ≤ 325946827647861056077 * 16^9 := by decide +kernel
private theorem at32 : opening 32 9 8 WidthRun9B2.result ≤ 75965713743600042149 * 32^9 := by decide +kernel
private theorem at64 : opening 64 9 8 WidthRun9B2.result ≤ 20630613142305512681 * 64^9 := by decide +kernel
theorem replay9 : ReplayBound 9 :=
  mkReplay (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (initOK 9 8 Profile17B9.at10 WidthRun9B10.ok) Profile17B9.checked WidthRun9B9.ok) Profile17B9.at8 WidthRun9B8.ok) Profile17B7.checked WidthRun9B7.ok) Profile17B7.at6 WidthRun9B6.ok) Profile17B7.at5 WidthRun9B5.ok) Profile17B7.at4 WidthRun9B4.ok) Profile17B7.at3 WidthRun9B3.ok) Profile17B7.at2 WidthRun9B2.ok) at16 at32 at64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
