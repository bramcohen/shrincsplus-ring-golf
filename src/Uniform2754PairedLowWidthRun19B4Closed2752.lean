import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun19B5.result
def raw := trimStage Profile28B7.data 19 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "5B(jok|%dJdX8;Y`+MbRTUHHhkt(?d>x)m~9Y&$YGxZde)isFVYv#uZPdB$Kd(ew^Lh3)chj=pYvFxbnh#kR&UtOJU`PH|5_nUU(e+=+8`1tO)AO?:4M>UQ:`3P&t@U((^4g^Pm|W:bo~@&RoHG}TBUV}7|<4@Q#k65ZQSbjy%W=|n)_W7Q2|Do<>J|L<|#4*Vvz_35e8sBiz#N)KB:r3pBAP{kWy7r(NKI?>lB7zQwYM0s@g|v*FO34ms=!G6|%CfL7cxj9oVC+4d3}$_{P6qaV;nN!7EJ4Us8V:TlMa*=Q)_5uVbAw~1uxX66y<MWcER&?A")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 19
def result := layer 19 raw offers enormous
theorem broadOK : wideTest 19 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 1 := by decide +kernel
theorem part1 : test raw offers 1 1 = true := P f1
private theorem f2 : F mask raw 2 2 := by decide +kernel
theorem part2 : test raw offers 2 2 = true := P f2
private theorem f4 : F mask raw 4 2 := by decide +kernel
theorem part4 : test raw offers 4 2 = true := P f4
private theorem f6 : F mask raw 6 2 := by decide +kernel
theorem part6 : test raw offers 6 2 = true := P f6
private theorem f8 : F mask raw 8 1 := by decide +kernel
theorem part8 : test raw offers 8 1 = true := P f8
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (M (f0) f1) f2) f4) f6) f8)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B4
