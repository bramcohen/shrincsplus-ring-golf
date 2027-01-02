import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 15 8 5 WidthRun15B6.result
def mask : Nat := (eval% MaskColumns.widthMask "2eQIgkpi!&{`3NA(#J!T4_;~__c5ZmlZ`bj7L#|6(y7}}AW*Zj1YaY#@Qpj~`ci7<sGU`67j+ud!;K6Mao2QM)5uQjbm^{ip8%mJ>07aJ;VPEYTF}@m22(O4M2ywEH!HBp(h~@=eN!(oG1Eb3IR1NXwixvJcZ|H8W`uG9H;WYUD&uQxGZ!Ti?}b1W_SB0IL~f~8qA&k>9M1")
def result := mkRes 15 mask raw
theorem ok : Ok 15 mask raw := ok_of 15 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 2)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B5
