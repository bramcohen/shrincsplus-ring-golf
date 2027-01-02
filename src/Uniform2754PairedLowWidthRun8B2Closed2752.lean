import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B2
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun8B3.result
def raw := trimStage Profile17B7.data 8 8 2 source
def mask : Nat := (eval% MaskColumns.widthMask "1{n3r^n)v2To:T*Tr8+i7M!SM*>DHQb&@`toL9FFh3=2f!nL4A3{HW8Rx+g2abOCx7ig_D;WPxZ&_(:YA)FW!ardq^8IxqJ`^gd=J7S|;uLM%")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 8
def result := layer 8 raw offers enormous
theorem broadOK : wideTest 8 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B2
