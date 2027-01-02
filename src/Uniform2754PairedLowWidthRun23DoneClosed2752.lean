import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowProfile28B9OK
import Uniform2754PairedLowProfile28B7OK
import Uniform2754PairedLowWidthRun23B2Closed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1 (opening)
open _root_.Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
private theorem at16 : opening 16 23 8 WidthRun23B2.result ≤ 2639654191387938388689417 * 16^23 := by decide +kernel
private theorem at32 : opening 32 23 8 WidthRun23B2.result ≤ 489203933856576043950502 * 32^23 := by decide +kernel
private theorem at64 : opening 64 23 8 WidthRun23B2.result ≤ 123020898730809292234319 * 64^23 := by decide +kernel
theorem replay23 : ReplayBound 23 :=
  mkReplay (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (initOK 23 8 Profile28B9.at10 WidthRun23B10.ok) Profile28B9.checked WidthRun23B9.ok) Profile28B9.at8 WidthRun23B8.ok) Profile28B7.checked WidthRun23B7.ok) Profile28B7.at6 WidthRun23B6.ok) Profile28B7.at5 WidthRun23B5.ok) Profile28B7.at4 WidthRun23B4.ok) Profile28B7.at3 WidthRun23B3.ok) Profile28B7.at2 WidthRun23B2.ok) at16 at32 at64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
