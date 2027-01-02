import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B5
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun16B6.result
def raw := trimStage Profile17B7.data 16 8 5 source
def mask : Nat := (eval% MaskColumns.widthMask "T1zGrD81iu0QgWR37H8E<T~kp>zDrrL;x^Q8rr{KQINB;?jowO9_`NJ4L23js;:ek{2+>i7:|lHDn0<a~c~F+go3<t$$FLZ`a&}Y;R1ZATLMr(U>7WoH0dwdFHl(y:Wl(Ys2%OPbb1=#Lee+uir3KAc&^AyN$=J%02nug7npVFzMwp&sD(6z|L&81@(")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem broadOK : wideTest 16 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B5
