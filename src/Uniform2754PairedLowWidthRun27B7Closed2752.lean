import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B7
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun27B8.result
def raw := trimStage Profile28B7.data 27 9 7 source
def mask : Nat := (eval% MaskColumns.widthMask "6}BOR+R)AzX1LeXekH54o|AXTIoDL1l+Sv;=y>L;FdPcWlb2<DX;qM3f^|&:oR4%{xP(EI(&UjsoIP;Ew7op>+ZJmr$HZPoe@rBW0K:MWfjR)+?~2p+XB&Kd~d8>^I(&MPxS~U40tfE6QJ(Mn8vhDFzLq_FuFSwH<%cf_X2<Dy7#:fq^G;dP`q@k5c({^V_I1RAv?=~vQ2#wmGg23tQv93")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 27
def result := layer 27 raw offers enormous
theorem broadOK : wideTest 27 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B7
