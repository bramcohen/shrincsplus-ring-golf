import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun21B5.result
def raw := trimStage Profile28B7.data 21 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "VIu?PAe^):&KcL`+&GE#Fs5Qzt(RY7;&1@gJl)5LQ1g=u*;qlld(j{T!Ntk_lB##qzVizsaVW$XiqGq:7l0TdHtTPYbNPGxS%{}cnChq1he03{YIvOX86N5:YRup!nJO+Bd1Jq{Xc^oudpsxZn$4;_~Sf2v!wFx`>QTnAW#i%8d)ZUw3bi^+VG}XMUWeos*{P06MVS@Y|0q%^bz26n4<APPFuF<mk8+>k>kfac5AZt1vuKHB@l8zG%8W64ShlErjss(xeEj4sNHhBcaoxpx;f^zy^0oLYfU7wBqJLaB`t3Vk1pljJvmSHf6+|SkMnlsHp=T(4hkXjN=ioR|YUVw<k9tAoz}(#61!j5>oE>i80`qGV<OEE`qJx}b9p9t|8sw*rHQ^OR)m")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 21
def result := layer 21 raw offers enormous
theorem broadOK : wideTest 21 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B4
