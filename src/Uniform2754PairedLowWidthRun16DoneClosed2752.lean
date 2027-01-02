import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowProfile17B9OK
import Uniform2754PairedLowProfile17B7OK
import Uniform2754PairedLowWidthRun16B2Closed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1 (opening)
open _root_.Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
private theorem at16 : opening 16 16 8 WidthRun16B2.result ≤ 58345376451157988919965 * 16^16 := by decide +kernel
private theorem at32 : opening 32 16 8 WidthRun16B2.result ≤ 12455723357203078651957 * 32^16 := by decide +kernel
private theorem at64 : opening 64 16 8 WidthRun16B2.result ≤ 3231391510780730857945 * 64^16 := by decide +kernel
theorem replay16 : ReplayBound 16 :=
  mkReplay (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (initOK 16 8 Profile17B9.at10 WidthRun16B10.ok) Profile17B9.checked WidthRun16B9.ok) Profile17B9.at8 WidthRun16B8.ok) Profile17B7.checked WidthRun16B7.ok) Profile17B7.at6 WidthRun16B6.ok) Profile17B7.at5 WidthRun16B5.ok) Profile17B7.at4 WidthRun16B4.ok) Profile17B7.at3 WidthRun16B3.ok) Profile17B7.at2 WidthRun16B2.ok) at16 at32 at64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
