import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B8
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun13B9.result
def raw := trimStage Profile17B9.data 13 8 8 source
def mask : Nat := (eval% MaskColumns.widthMask "8C2}{jz^pZbOooENsb}6pW7x(hwbvYoK6;D#JOYJBAC54kzufu5HY4V@rJR4~cdmi_o(pnvb3:FuGbK}utNaixTI<VJ19P:6FwMe&$JEOG`)6p0^+T$psJ#P@5&?rS%VXXef_mndWNngl1S2yMQxNP?4gP>")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 13
def result := layer 13 raw offers enormous
theorem broadOK : wideTest 13 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 3 := by decide +kernel
theorem part0 : test raw offers 0 3 = true := P f0
private theorem f3 : F mask raw 3 6 := by decide +kernel
theorem part3 : test raw offers 3 6 = true := P f3
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f3)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B8
