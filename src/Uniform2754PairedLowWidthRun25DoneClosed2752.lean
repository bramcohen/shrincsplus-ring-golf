import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowProfile28B9OK
import Uniform2754PairedLowProfile28B7OK
import Uniform2754PairedLowWidthRun25B2Closed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1 (opening)
open _root_.Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
private theorem at16 : opening 16 25 8 WidthRun25B2.result ≤ 6997847622482497883394008 * 16^25 := by decide +kernel
private theorem at32 : opening 32 25 8 WidthRun25B2.result ≤ 1217356520157723898280904 * 32^25 := by decide +kernel
private theorem at64 : opening 64 25 8 WidthRun25B2.result ≤ 302492591369167615433533 * 64^25 := by decide +kernel
theorem replay25 : ReplayBound 25 :=
  mkReplay (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (initOK 25 8 Profile28B9.at10 WidthRun25B10.ok) Profile28B9.checked WidthRun25B9.ok) Profile28B9.at8 WidthRun25B8.ok) Profile28B7.checked WidthRun25B7.ok) Profile28B7.at6 WidthRun25B6.ok) Profile28B7.at5 WidthRun25B5.ok) Profile28B7.at4 WidthRun25B4.ok) Profile28B7.at3 WidthRun25B3.ok) Profile28B7.at2 WidthRun25B2.ok) at16 at32 at64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
