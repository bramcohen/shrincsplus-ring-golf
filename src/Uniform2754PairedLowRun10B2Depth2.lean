import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowFree
import Uniform2754PairedLowRun10B4
import Uniform2754PairedLowKeep10B3
set_option autoImplicit false

/- Depth 2 cost test for `Run10B2`: the layers B3 down to B3 are computed without their column tables
(`layerFree` with the retention mask), starting from `Run10B4.result`; the five values of the earlier test
are proved for the table-free `raw2`. Imports: the Run10B4 table and the small `Keep` modules. -/
namespace Alias29.PairLite.Tape.P1.Compact.Run10B2Depth2
open FastRows Alias29.PairLite.Tape.P1 Alias29.PairLite.Tape.P1.Free
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000

def src4 := Run10B4.result
def raw3 := trimStage Profile17B7.data 10 8 3 src4
def result3 := layerFree keep3 raw3
def raw2 := trimStage Profile17B7.data 10 8 2 result3

theorem p000_f0k1 : raw2 false 0 1 0 0 0 + 1 = 83043628188965342691080936 := by decide +kernel
theorem p260_f0k1 : raw2 false 0 1 2 6 0 + 1 = 239358927142635938910869398 := by decide +kernel
theorem p340_f0k2 : raw2 false 0 2 3 4 0 + 1 = 14513300584548920818962153782 := by decide +kernel
theorem p510_f2k3 : raw2 false 2 3 5 1 0 + 1 = 2464732391735339639841879485 := by decide +kernel
theorem p000_f2k5 : raw2 false 2 5 0 0 0 + 1 = 6339805848667935864787492209 := by decide +kernel

end Alias29.PairLite.Tape.P1.Compact.Run10B2Depth2
