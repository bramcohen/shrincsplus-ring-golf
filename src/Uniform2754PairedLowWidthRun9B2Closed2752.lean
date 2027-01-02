import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B2
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B3.result
def raw := trimStage Profile17B7.data 9 8 2 source
def mask : Nat := (eval% MaskColumns.widthMask "!(!=^&0PxCMM#~qqM?FhOFEKkDqQe(}2+!k+:cS#g=FhE(H(oNP4wP@%EE48R>6q+R3F$11o{Uan+8TA+w)*1mUm3W;uqttB~@qUKF^@`1=Wb)h")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 9
def result := layer 9 raw offers enormous
theorem broadOK : wideTest 9 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B2
