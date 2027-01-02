import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowProfile28B9OK
import Uniform2754PairedLowProfile28B7OK
import Uniform2754PairedLowWidthRun26B2Closed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1 (opening)
open _root_.Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
private theorem at16 : opening 16 26 9 WidthRun26B2.result ≤ 11063234639598400984553195 * 16^26 := by decide +kernel
private theorem at32 : opening 32 26 9 WidthRun26B2.result ≤ 1876747877594391814725860 * 32^26 := by decide +kernel
private theorem at64 : opening 64 26 9 WidthRun26B2.result ≤ 464378379576858773585072 * 64^26 := by decide +kernel
theorem replay26 : ReplayBound 26 :=
  mkReplay (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (initOK 26 9 Profile28B9.at10 WidthRun26B10.ok) Profile28B9.checked WidthRun26B9.ok) Profile28B9.at8 WidthRun26B8.ok) Profile28B7.checked WidthRun26B7.ok) Profile28B7.at6 WidthRun26B6.ok) Profile28B7.at5 WidthRun26B5.ok) Profile28B7.at4 WidthRun26B4.ok) Profile28B7.at3 WidthRun26B3.ok) Profile28B7.at2 WidthRun26B2.ok) at16 at32 at64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
