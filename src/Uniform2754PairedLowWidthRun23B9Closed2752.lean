import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B9
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun23B10.result
def raw := trimStage Profile28B9.data 23 8 9 source
def mask : Nat := (eval% MaskColumns.widthMask "1Zeg>Li%^Tj=J^rDm`jb_&S#=*?X5XX}*R@TC}x6:v9Gh;ppzz~6IoF0psPHhH`Ms5aN6X6yETTHhhPvM=:3+~{q*n{nP8GD{oZ0Ym+?v>4l_xh:JYu6&:r{I9sE$^^:34O7uyB4C$b{l0*v$igo6D^{RWC_a@$)6")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 23
def result := layer 23 raw offers enormous
theorem broadOK : wideTest 23 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 3 := by decide +kernel
theorem part2 : test raw offers 2 3 = true := P f2
private theorem f5 : F mask raw 5 4 := by decide +kernel
theorem part5 : test raw offers 5 4 = true := P f5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B9
