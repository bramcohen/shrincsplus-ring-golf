import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowProfile28B9OK
import Uniform2754PairedLowProfile28B7OK
import Uniform2754PairedLowWidthRun24B2Closed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1 (opening)
open _root_.Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
private theorem at16 : opening 16 24 8 WidthRun24B2.result ≤ 4315418314356909939104235 * 16^24 := by decide +kernel
private theorem at32 : opening 32 24 8 WidthRun24B2.result ≤ 776158416644517194544321 * 32^24 := by decide +kernel
private theorem at64 : opening 64 24 8 WidthRun24B2.result ≤ 194119437159585036410342 * 64^24 := by decide +kernel
theorem replay24 : ReplayBound 24 :=
  mkReplay (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (initOK 24 8 Profile28B9.at10 WidthRun24B10.ok) Profile28B9.checked WidthRun24B9.ok) Profile28B9.at8 WidthRun24B8.ok) Profile28B7.checked WidthRun24B7.ok) Profile28B7.at6 WidthRun24B6.ok) Profile28B7.at5 WidthRun24B5.ok) Profile28B7.at4 WidthRun24B4.ok) Profile28B7.at3 WidthRun24B3.ok) Profile28B7.at2 WidthRun24B2.ok) at16 at32 at64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
