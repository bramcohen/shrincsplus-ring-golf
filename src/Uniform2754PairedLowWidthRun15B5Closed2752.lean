import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B5
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun15B6.result
def raw := trimStage Profile17B7.data 15 8 5 source
def mask : Nat := (eval% MaskColumns.widthMask "2eQIgkpi!&{`3NA(#J!T4_;~__c5ZmlZ`bj7L#|6(y7}}AW*Zj1YaY#@Qpj~`ci7<sGU`67j+ud!;K6Mao2QM)5uQjbm^{ip8%mJ>07aJ;VPEYTF}@m22(O4M2ywEH!HBp(h~@=eN!(oG1Eb3IR1NXwixvJcZ|H8W`uG9H;WYUD&uQxGZ!Ti?}b1W_SB0IL~f~8qA&k>9M1")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 15
def result := layer 15 raw offers enormous
theorem broadOK : wideTest 15 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 2 := by decide +kernel
theorem part1 : test raw offers 1 2 = true := P f1
private theorem f3 : F mask raw 3 2 := by decide +kernel
theorem part3 : test raw offers 3 2 = true := P f3
private theorem f5 : F mask raw 5 4 := by decide +kernel
theorem part5 : test raw offers 5 4 = true := P f5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (f0) f1) f3) f5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B5
