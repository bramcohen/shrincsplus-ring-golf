import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowProfile28B9OK
import Uniform2754PairedLowProfile28B7OK
import Uniform2754PairedLowWidthRun27B2Closed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1 (opening)
open _root_.Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
private theorem at16 : opening 16 27 9 WidthRun27B2.result ≤ 17587511640728945981153377 * 16^27 := by decide +kernel
private theorem at32 : opening 32 27 9 WidthRun27B2.result ≤ 2879046777733278586519100 * 32^27 := by decide +kernel
private theorem at64 : opening 64 27 9 WidthRun27B2.result ≤ 707702512419456595576260 * 64^27 := by decide +kernel
theorem replay27 : ReplayBound 27 :=
  mkReplay (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (initOK 27 9 Profile28B9.at10 WidthRun27B10.ok) Profile28B9.checked WidthRun27B9.ok) Profile28B9.at8 WidthRun27B8.ok) Profile28B7.checked WidthRun27B7.ok) Profile28B7.at6 WidthRun27B6.ok) Profile28B7.at5 WidthRun27B5.ok) Profile28B7.at4 WidthRun27B4.ok) Profile28B7.at3 WidthRun27B3.ok) Profile28B7.at2 WidthRun27B2.ok) at16 at32 at64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
