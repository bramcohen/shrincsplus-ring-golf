import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowProfile28B9OK
import Uniform2754PairedLowProfile28B7OK
import Uniform2754PairedLowWidthRun21B2Closed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1 (opening)
open _root_.Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
private theorem at16 : opening 16 21 8 WidthRun21B2.result ≤ 957931848783187779537242 * 16^21 := by decide +kernel
private theorem at32 : opening 32 21 8 WidthRun21B2.result ≤ 186880016633323913852995 * 32^21 := by decide +kernel
private theorem at64 : opening 64 21 8 WidthRun21B2.result ≤ 47439624163223409758640 * 64^21 := by decide +kernel
theorem replay21 : ReplayBound 21 :=
  mkReplay (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (initOK 21 8 Profile28B9.at10 WidthRun21B10.ok) Profile28B9.checked WidthRun21B9.ok) Profile28B9.at8 WidthRun21B8.ok) Profile28B7.checked WidthRun21B7.ok) Profile28B7.at6 WidthRun21B6.ok) Profile28B7.at5 WidthRun21B5.ok) Profile28B7.at4 WidthRun21B4.ok) Profile28B7.at3 WidthRun21B3.ok) Profile28B7.at2 WidthRun21B2.ok) at16 at32 at64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
