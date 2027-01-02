import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B10
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 16)
def raw := trimStage Profile17B9.data 16 8 10 source
def mask : Nat := (eval% MaskColumns.widthMask "UAo3BEp:Y%e2+Qe{M=o05kVk%qb@o0r_1+bcY_z71wdA1>0DgSX0%%Xu#x~X@d0<+4@nsO=b`k`3_9<OtY&3;zY5%Hs_@Q{?vHiY{L64lrs_H$5h9DvXj!ko0")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem broadOK : wideTest 16 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 4 := by decide +kernel
theorem part0 : test raw offers 0 4 = true := P f0
private theorem f4 : F mask raw 4 5 := by decide +kernel
theorem part4 : test raw offers 4 5 = true := P f4
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f4)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B10
