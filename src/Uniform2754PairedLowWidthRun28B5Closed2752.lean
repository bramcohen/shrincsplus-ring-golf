import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B5
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun28B6.result
def raw := trimStage Profile28B7.data 28 9 5 source
def mask : Nat := (eval% MaskColumns.widthMask "5DS!^RkongAakQ#W)gSn{Pk`*zFSYApBdsa_(n**vl!I&zlu{NAbRuK)0XW&&LyYsV&VCdbr?6)6j)*l!EazL5?2vpBo{}}xz=3wvltbjug4th0lBkUKwQO+&EmPg7cxjSDT<2D|s?EKIS+l#AN<~XW9mUSX)eL?3*F#ecA2+5=hd<Ddb?Q>1*w>WN*@Z4KQQpF}?Nmmf=I!2b^|_yd>m*dRdgjwSAy+GE|MwmoBVS~Vm8tC=2L7~eQ6@X3dKrRL+QLj8$mN1>KZuhTwSAL?19hMlww3(_%m8vaRFmaYBX#AOSrgx(ekdl+PE7bm0pm_n@x{1")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 28
def result := layer 28 raw offers enormous
theorem broadOK : wideTest 28 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 1 := by decide +kernel
theorem part1 : test raw offers 1 1 = true := P f1
private theorem f2 : F mask raw 2 2 := by decide +kernel
theorem part2 : test raw offers 2 2 = true := P f2
private theorem f4 : F mask raw 4 1 := by decide +kernel
theorem part4 : test raw offers 4 1 = true := P f4
private theorem f5 : F mask raw 5 1 := by decide +kernel
theorem part5 : test raw offers 5 1 = true := P f5
private theorem f6 : F mask raw 6 1 := by decide +kernel
theorem part6 : test raw offers 6 1 = true := P f6
private theorem f7 : F mask raw 7 1 := by decide +kernel
theorem part7 : test raw offers 7 1 = true := P f7
private theorem f8 : F mask raw 8 1 := by decide +kernel
theorem part8 : test raw offers 8 1 = true := P f8
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (M (M (M (f0) f1) f2) f4) f5) f6) f7) f8)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B5
