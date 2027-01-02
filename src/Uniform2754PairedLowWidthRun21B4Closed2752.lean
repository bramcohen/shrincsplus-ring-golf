import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 21 8 4 WidthRun21B5.result
def mask : Nat := (eval% MaskColumns.widthMask "VIu?PAe^):&KcL`+&GE#Fs5Qzt(RY7;&1@gJl)5LQ1g=u*;qlld(j{T!Ntk_lB##qzVizsaVW$XiqGq:7l0TdHtTPYbNPGxS%{}cnChq1he03{YIvOX86N5:YRup!nJO+Bd1Jq{Xc^oudpsxZn$4;_~Sf2v!wFx`>QTnAW#i%8d)ZUw3bi^+VG}XMUWeos*{P06MVS@Y|0q%^bz26n4<APPFuF<mk8+>k>kfac5AZt1vuKHB@l8zG%8W64ShlErjss(xeEj4sNHhBcaoxpx;f^zy^0oLYfU7wBqJLaB`t3Vk1pljJvmSHf6+|SkMnlsHp=T(4hkXjN=ioR|YUVw<k9tAoz}(#61!j5>oE>i80`qGV<OEE`qJx}b9p9t|8sw*rHQ^OR)m")
def result := mkRes 21 mask raw
theorem ok : Ok 21 mask raw := ok_of 21 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B4
