import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 11 8 5 WidthRun11B6.result
def mask : Nat := (eval% MaskColumns.widthMask "2ysf_n7Mep|=|lPrv!uniu{d(sY4:PLKAyhpqY(DPA!43eBPT6ch)cod}plAQ8sfIf#tPH^;3bGQI}VxdE*%Bo1nEJh=|u9>x|=v%r60@}*qFi(=0K_wvfR;FQg(2V)R;5@h<kK3+<>DllFu8Y{{RD=}J+?QjbL|@BqvFq@Y|7hZey&K3r:AWqyI7H(!eT)5uYrVnBqmNKWTUP#z8%")
def result := mkRes 11 mask raw
theorem ok : Ok 11 mask raw := ok_of 11 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B5
