import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B10
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 11)
def raw := trimStage Profile17B9.data 11 8 10 source
def mask : Nat := (eval% MaskColumns.widthMask "FA)^YYPw92vflCOAIukNf7rjw!JFFX{a}#?oHp)~cRoDE4=Vtb=Sw:ETb_IrKfx1YQftf$?a$dnq@o!08I774`=R*UU~q=^Xdiwb_RBQ1rj)Fjz6YZ9dX*FGf^le{3JpwtERP*6%::")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 11
def result := layer 11 raw offers enormous
theorem broadOK : wideTest 11 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B10
