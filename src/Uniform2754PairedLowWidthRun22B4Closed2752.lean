import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun22B5.result
def raw := trimStage Profile28B7.data 22 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "FpT%%yi<N;fD<g4!+0:(L^>1p4zvBNy`|EHvj=1>W;vwE61&Gmu*$3P46h4l5BrYoEa#UKEZtFS*u{frGfpn5Xqt~@13jhK|xeSWdKow6K^u)V!e$$9=y+@6G1!KfM{v8!OLcbD@VlzT+TXM&!`8):KT6kx:pDz`D!|$e`Nm>YS?ly(X>b)Z_%MDDJsw#q2W`0s>WAH#gC3W:j|=NkL9!NRR`aHuBRZ;s=>$=*{fSUCwSo9);t2o$^C<=1t*;q8GhsDvk3r)Ggoup6#MyUzH`OVxxO>1!)lYsEo`G}Jf#v2qt):o@`TpV4q!_TZqX}r#R4Q9WhhNLiKEkA)x!!LNd)2SJre<<y*Niiu_*0<*|#OX2R!")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 22
def result := layer 22 raw offers enormous
theorem broadOK : wideTest 22 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 1 := by decide +kernel
theorem part1 : test raw offers 1 1 = true := P f1
private theorem f2 : F mask raw 2 2 := by decide +kernel
theorem part2 : test raw offers 2 2 = true := P f2
private theorem f4 : F mask raw 4 1 := by decide +kernel
theorem part4 : test raw offers 4 1 = true := P f4
private theorem f5 : F mask raw 5 2 := by decide +kernel
theorem part5 : test raw offers 5 2 = true := P f5
private theorem f7 : F mask raw 7 2 := by decide +kernel
theorem part7 : test raw offers 7 2 = true := P f7
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (M (f0) f1) f2) f4) f5) f7)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B4
