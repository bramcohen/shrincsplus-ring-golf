import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowProfile17B9OK
import Uniform2754PairedLowProfile17B7OK
import Uniform2754PairedLowWidthRun17B2Closed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1 (opening)
open _root_.Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
private theorem at16 : opening 16 17 8 WidthRun17B2.result ≤ 106180550152374117735121 * 16^17 := by decide +kernel
private theorem at32 : opening 32 17 8 WidthRun17B2.result ≤ 22339635881544586560644 * 32^17 := by decide +kernel
private theorem at64 : opening 64 17 8 WidthRun17B2.result ≤ 5770657797253465656780 * 64^17 := by decide +kernel
theorem replay17 : ReplayBound 17 :=
  mkReplay (nextOKS (nextOKS (nextOKS (nextOKS (nextOKS (nextOKS (nextOKS (nextOKS (initOKS 17 8 Profile17B9.at10 WidthRun17B10.ok) Profile17B9.checked WidthRun17B9.ok) Profile17B9.at8 WidthRun17B8.ok) Profile17B7.checked WidthRun17B7.ok) Profile17B7.at6 WidthRun17B6.ok) Profile17B7.at5 WidthRun17B5.ok) Profile17B7.at4 WidthRun17B4.ok) Profile17B7.at3 WidthRun17B3.ok) Profile17B7.at2 WidthRun17B2.ok) at16 at32 at64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
