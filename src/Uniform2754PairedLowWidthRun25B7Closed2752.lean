import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B7
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun25B8.result
def raw := trimStage Profile28B7.data 25 8 7 source
def mask : Nat := (eval% MaskColumns.widthMask "kAvQ|n@~5jD9Y&M:tWrr`PG%;Gt$>&CXW%5Q7KlrE:#^KYZ#eZCo8P;w1L(R?UjAvw)$4&`t3~e:RJ^UmMUAnXB1s_C27LKijQZ9!(>D&}B%`T*D|SWFmn~Aa+Mn?3B;9+cZ1;l0_:!(DL|&{omACjEodkLUhN;EJ`X0gh2)>%ph%K29qERlW++l{CRRQM(YnZOa#_F|X|:brN#)sUnbG`>EU+27$D")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 25
def result := layer 25 raw offers enormous
theorem broadOK : wideTest 25 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 1 := by decide +kernel
theorem part1 : test raw offers 1 1 = true := P f1
private theorem f2 : F mask raw 2 2 := by decide +kernel
theorem part2 : test raw offers 2 2 = true := P f2
private theorem f4 : F mask raw 4 2 := by decide +kernel
theorem part4 : test raw offers 4 2 = true := P f4
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (f0) f1) f2) f4) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B7
