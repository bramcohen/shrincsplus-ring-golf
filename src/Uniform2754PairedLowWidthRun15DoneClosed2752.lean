import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowProfile17B9OK
import Uniform2754PairedLowProfile17B7OK
import Uniform2754PairedLowWidthRun15B2Closed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1 (opening)
open _root_.Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
private theorem at16 : opening 16 15 8 WidthRun15B2.result ≤ 31259412338731354984516 * 16^15 := by decide +kernel
private theorem at32 : opening 32 15 8 WidthRun15B2.result ≤ 6765307123458885638616 * 32^15 := by decide +kernel
private theorem at64 : opening 64 15 8 WidthRun15B2.result ≤ 1763671543783178284353 * 64^15 := by decide +kernel
theorem replay15 : ReplayBound 15 :=
  mkReplay (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (nextOK (initOK 15 8 Profile17B9.at10 WidthRun15B10.ok) Profile17B9.checked WidthRun15B9.ok) Profile17B9.at8 WidthRun15B8.ok) Profile17B7.checked WidthRun15B7.ok) Profile17B7.at6 WidthRun15B6.ok) Profile17B7.at5 WidthRun15B5.ok) Profile17B7.at4 WidthRun15B4.ok) Profile17B7.at3 WidthRun15B3.ok) Profile17B7.at2 WidthRun15B2.ok) at16 at32 at64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
