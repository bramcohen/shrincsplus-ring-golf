import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowProfile28B9OK
import Uniform2754PairedLowProfile28B7OK
import Uniform2754PairedLowWidthRun19B2Closed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1 (opening)
open _root_.Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
private theorem at16 : opening 16 19 8 WidthRun19B2.result ≤ 330007429150988624473691 * 16^19 := by decide +kernel
private theorem at32 : opening 32 19 8 WidthRun19B2.result ≤ 67107273569471554996336 * 32^19 := by decide +kernel
private theorem at64 : opening 64 19 8 WidthRun19B2.result ≤ 17187106248018010795218 * 64^19 := by decide +kernel
theorem replay19 : ReplayBound 19 :=
  mkReplay (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (initOK 19 8 Profile28B9.at10 WidthRun19B10.ok) Profile28B9.checked WidthRun19B9.ok) Profile28B9.at8 WidthRun19B8.ok) Profile28B7.checked WidthRun19B7.ok) Profile28B7.at6 WidthRun19B6.ok) Profile28B7.at5 WidthRun19B5.ok) Profile28B7.at4 WidthRun19B4.ok) Profile28B7.at3 WidthRun19B3.ok) Profile28B7.at2 WidthRun19B2.ok) at16 at32 at64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
