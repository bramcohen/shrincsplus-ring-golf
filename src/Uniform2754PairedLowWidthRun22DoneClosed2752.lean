import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowProfile28B9OK
import Uniform2754PairedLowProfile28B7OK
import Uniform2754PairedLowWidthRun22B2Closed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1 (opening)
open _root_.Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
private theorem at16 : opening 16 22 8 WidthRun22B2.result ≤ 1599083399733989092328807 * 16^22 := by decide +kernel
private theorem at32 : opening 32 22 8 WidthRun22B2.result ≤ 304543444775922198376947 * 32^22 := by decide +kernel
private theorem at64 : opening 64 22 8 WidthRun22B2.result ≤ 76974485289885978483391 * 64^22 := by decide +kernel
theorem replay22 : ReplayBound 22 :=
  mkReplay (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (initOK 22 8 Profile28B9.at10 WidthRun22B10.ok) Profile28B9.checked WidthRun22B9.ok) Profile28B9.at8 WidthRun22B8.ok) Profile28B7.checked WidthRun22B7.ok) Profile28B7.at6 WidthRun22B6.ok) Profile28B7.at5 WidthRun22B5.ok) Profile28B7.at4 WidthRun22B4.ok) Profile28B7.at3 WidthRun22B3.ok) Profile28B7.at2 WidthRun22B2.ok) at16 at32 at64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
