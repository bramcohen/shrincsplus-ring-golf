import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowProfile17B9OK
import Uniform2754PairedLowProfile17B7OK
import Uniform2754PairedLowWidthRun11B2Closed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1 (opening)
open _root_.Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
private theorem at16 : opening 16 11 8 WidthRun11B2.result ≤ 1829151520226718329433 * 16^11 := by decide +kernel
private theorem at32 : opening 32 11 8 WidthRun11B2.result ≤ 415341579790836685594 * 32^11 := by decide +kernel
private theorem at64 : opening 64 11 8 WidthRun11B2.result ≤ 110819360133013704746 * 64^11 := by decide +kernel
theorem replay11 : ReplayBound 11 :=
  mkReplay (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (initOK 11 8 Profile17B9.at10 WidthRun11B10.ok) Profile17B9.checked WidthRun11B9.ok) Profile17B9.at8 WidthRun11B8.ok) Profile17B7.checked WidthRun11B7.ok) Profile17B7.at6 WidthRun11B6.ok) Profile17B7.at5 WidthRun11B5.ok) Profile17B7.at4 WidthRun11B4.ok) Profile17B7.at3 WidthRun11B3.ok) Profile17B7.at2 WidthRun11B2.ok) at16 at32 at64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
