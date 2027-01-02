import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowProfile28B9OK
import Uniform2754PairedLowProfile28B7OK
import Uniform2754PairedLowWidthRun28B2Closed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1 (opening)
open _root_.Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
private theorem at16 : opening 16 28 9 WidthRun28B2.result ≤ 27781366232334212577332587 * 16^28 := by decide +kernel
private theorem at32 : opening 32 28 9 WidthRun28B2.result ≤ 4375535129671579929686071 * 32^28 := by decide +kernel
private theorem at64 : opening 64 28 9 WidthRun28B2.result ≤ 1067607806413527155889053 * 64^28 := by decide +kernel
theorem replay28 : ReplayBound 28 :=
  mkReplay (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (initOK 28 9 Profile28B9.at10 WidthRun28B10.ok) Profile28B9.checked WidthRun28B9.ok) Profile28B9.at8 WidthRun28B8.ok) Profile28B7.checked WidthRun28B7.ok) Profile28B7.at6 WidthRun28B6.ok) Profile28B7.at5 WidthRun28B5.ok) Profile28B7.at4 WidthRun28B4.ok) Profile28B7.at3 WidthRun28B3.ok) Profile28B7.at2 WidthRun28B2.ok) at16 at32 at64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
