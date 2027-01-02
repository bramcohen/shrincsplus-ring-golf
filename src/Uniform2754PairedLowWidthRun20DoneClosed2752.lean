import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowProfile28B9OK
import Uniform2754PairedLowProfile28B7OK
import Uniform2754PairedLowWidthRun20B2Closed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1 (opening)
open _root_.Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
private theorem at16 : opening 16 20 8 WidthRun20B2.result ≤ 566437163820129619955500 * 16^20 := by decide +kernel
private theorem at32 : opening 32 20 8 WidthRun20B2.result ≤ 112941064988399826446073 * 32^20 := by decide +kernel
private theorem at64 : opening 64 20 8 WidthRun20B2.result ≤ 28800669652783350977961 * 64^20 := by decide +kernel
theorem replay20 : ReplayBound 20 :=
  mkReplay (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (initOK 20 8 Profile28B9.at10 WidthRun20B10.ok) Profile28B9.checked WidthRun20B9.ok) Profile28B9.at8 WidthRun20B8.ok) Profile28B7.checked WidthRun20B7.ok) Profile28B7.at6 WidthRun20B6.ok) Profile28B7.at5 WidthRun20B5.ok) Profile28B7.at4 WidthRun20B4.ok) Profile28B7.at3 WidthRun20B3.ok) Profile28B7.at2 WidthRun20B2.ok) at16 at32 at64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
