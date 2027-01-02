import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowProfile17B9OK
import Uniform2754PairedLowProfile17B7OK
import Uniform2754PairedLowWidthRun14B2Closed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1 (opening)
open _root_.Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
private theorem at16 : opening 16 14 8 WidthRun14B2.result ≤ 16268503960072780838645 * 16^14 := by decide +kernel
private theorem at32 : opening 32 14 8 WidthRun14B2.result ≤ 3565191121716042243856 * 32^14 := by decide +kernel
private theorem at64 : opening 64 14 8 WidthRun14B2.result ≤ 933783594913294896225 * 64^14 := by decide +kernel
theorem replay14 : ReplayBound 14 :=
  mkReplay (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (initOK 14 8 Profile17B9.at10 WidthRun14B10.ok) Profile17B9.checked WidthRun14B9.ok) Profile17B9.at8 WidthRun14B8.ok) Profile17B7.checked WidthRun14B7.ok) Profile17B7.at6 WidthRun14B6.ok) Profile17B7.at5 WidthRun14B5.ok) Profile17B7.at4 WidthRun14B4.ok) Profile17B7.at3 WidthRun14B3.ok) Profile17B7.at2 WidthRun14B2.ok) at16 at32 at64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
