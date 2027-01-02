import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B8
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun8B9.result
def raw := trimStage Profile17B9.data 8 8 8 source
def mask : Nat := (eval% MaskColumns.widthMask "TxE*9)UGWc:0yHH$SweghKRXKrgazMc%U;OtnordU!|wU{`J*P@9RETq<?w*J%Z86S|EZM`;KMv:7P;H!ZLR4#=Pl:d20Q~$JGN!CA1@a2w;Z56}K*3WYfWfjAB?|AT*n_)|_<>4;Z$`Y5Sk4OT^p66_8us*Y@Cg2a^jG0O;uR5!hHAyS6kJI;VI:h5")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 8
def result := layer 8 raw offers enormous
theorem broadOK : wideTest 8 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B8
