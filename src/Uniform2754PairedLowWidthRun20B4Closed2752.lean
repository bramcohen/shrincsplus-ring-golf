import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun20B5.result
def raw := trimStage Profile28B7.data 20 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "xR}r8|Lg|5Vw0UQ7E|S?qMdeu`0$N~~5stobTfWxz5ym{?(M)%*U7i|3S4N;6fscLV4z(*g_5%5yr%#shLQa(Rh`Ecu|5MoMfPmegMp2_tWTGjrTMu6)7Ter1}|`t@q@h(h$4zQu6{#rFU!wR87S#dx%q$mVCV0mS5ZVty$%_$}PVedI(lRv+!XGWB1ll&B~YGd&UBIQ`qHFKuYe#B|m#>(iQVoUNA=j8M2NBjVZr$~v1|+fhr5eKEXppM8zhf!y:`*W|5B_97pWi=F>`cRJ&0Of3&Eu}2!koiO~Df2A}@xnuS~0encZoJv~bT=:NlCEa*KT;_+1UUeaXUt=+8EY=jN?K_4`Mhd4QF:C62z>{Y3?Hol#n6l_u<w")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 20
def result := layer 20 raw offers enormous
theorem broadOK : wideTest 20 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B4
