import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B10
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 19)
def raw := trimStage Profile28B9.data 19 8 10 source
def mask : Nat := (eval% MaskColumns.widthMask "32BVHgbu>s{POv=tX9bxo##9i=}#kYy|oM8=(OxuopWyWHSw_v5288eaKQwH)8OI>(Ko5?6}dk@`YJQ@&Up||)zA$4L{gr3@HdlH3<cS@B:PM9IWY)#*fGpguloxaNMk3i3BKs6A~T70HN{j|lhue?`")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 19
def result := layer 19 raw offers enormous
theorem broadOK : wideTest 19 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 4 := by decide +kernel
theorem part0 : test raw offers 0 4 = true := P f0
private theorem f4 : F mask raw 4 5 := by decide +kernel
theorem part4 : test raw offers 4 5 = true := P f4
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f4)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B10
