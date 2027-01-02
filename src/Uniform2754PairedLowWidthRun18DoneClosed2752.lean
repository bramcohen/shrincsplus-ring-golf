import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowProfile28B9OK
import Uniform2754PairedLowProfile28B7OK
import Uniform2754PairedLowWidthRun18B2Closed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1 (opening)
open _root_.Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
private theorem at16 : opening 16 18 8 WidthRun18B2.result ≤ 189021514716937587785056 * 16^18 := by decide +kernel
private theorem at32 : opening 32 18 8 WidthRun18B2.result ≤ 39121110225791391848144 * 32^18 := by decide +kernel
private theorem at64 : opening 64 18 8 WidthRun18B2.result ≤ 10059586999653014638613 * 64^18 := by decide +kernel
theorem replay18 : ReplayBound 18 :=
  mkReplay (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (initOK 18 8 Profile28B9.at10 WidthRun18B10.ok) Profile28B9.checked WidthRun18B9.ok) Profile28B9.at8 WidthRun18B8.ok) Profile28B7.checked WidthRun18B7.ok) Profile28B7.at6 WidthRun18B6.ok) Profile28B7.at5 WidthRun18B5.ok) Profile28B7.at4 WidthRun18B4.ok) Profile28B7.at3 WidthRun18B3.ok) Profile28B7.at2 WidthRun18B2.ok) at16 at32 at64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
