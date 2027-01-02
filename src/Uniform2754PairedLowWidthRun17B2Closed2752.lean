import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowWidthRun17B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B2
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun17B3.result
def raw := stage Profile17B7.data 17 8 2 source
def mask : Nat := (eval% MaskColumns.widthMask "S9NSGNX4AjB%e;1=ObCIBt%N|pUi{_ARN6(MidA?s!Q50hEnN{IVUxgf*sG^y&N~;l::rSVRGcCx@!g:51mP@l?rUHJq7)LN:Xx3jMWDYZ(OUWA?V}")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 17
def result := layer 17 raw offers enormous
theorem broadOK : wideTest 17 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B2
