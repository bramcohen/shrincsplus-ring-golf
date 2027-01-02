import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B10
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 8)
def raw := trimStage Profile17B9.data 8 8 10 source
def mask : Nat := (eval% MaskColumns.widthMask "WOm)D1Uga|dj7bWr;$afhjKZN!|hjnp7A+QSg`~a$Co1P&e>BeqQRYgOiDY0EnpMbChqK:37h8l>>?nPbl}iqT_0r95:kQ_kSDsvOzl#Cg>L@F;<%=)Va0?#_6R(wQmc")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 8
def result := layer 8 raw offers enormous
theorem broadOK : wideTest 8 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B10
