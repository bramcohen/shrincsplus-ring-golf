import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B5
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun12B6.result
def raw := trimStage Profile17B7.data 12 8 5 source
def mask : Nat := (eval% MaskColumns.widthMask "z`Lp_=sBAR}Vr=)>wNhU=FO^0o#ieX++0lu`0vrpR;mFCAIS^*cRr9#II9xj)~|TUiMskjteDzW2Qd4g|sv7T~zuT&op&*dKIak2=tnFq}XCf3$3r$2jy~8noJ%;~Q*B12>z6q#`_B@0DHoWO=|Ju#y=XWg``hX$3Eow@6|seV|?JD1u8")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 12
def result := layer 12 raw offers enormous
theorem broadOK : wideTest 12 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 2 := by decide +kernel
theorem part1 : test raw offers 1 2 = true := P f1
private theorem f3 : F mask raw 3 3 := by decide +kernel
theorem part3 : test raw offers 3 3 = true := P f3
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (f0) f1) f3) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B5
