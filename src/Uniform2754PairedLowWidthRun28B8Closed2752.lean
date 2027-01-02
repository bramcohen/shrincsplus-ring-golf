import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 28 9 8 WidthRun28B9.result
def mask : Nat := (eval% MaskColumns.widthMask "kAe^2e7y!WchOmhDlo(dbiJL)$ziiKF_S(G2g&TWh?EDkYF!(BSx_zj}dAK6pAk}nVd~Xdm|2d#Jql;qE+oLxA2LrkoU^`:4j%K+*M0Q}7U_`w8iKKM*bzufaz=p)&|xPf#yokWkmGXo^d^bAgJB|&2Cy|ygB5Xrp{_MQ`06`ss58edcRbQG?(Dw|v8|hhh9Wz~5%{{2gOtCswv@ukG_4P7tclbTn9")
def result := mkRes 28 mask raw
theorem ok : Ok 28 mask raw := ok_of 28 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B8
