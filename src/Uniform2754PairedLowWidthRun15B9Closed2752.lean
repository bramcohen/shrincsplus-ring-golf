import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B9
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun15B10.result
def raw := trimStage Profile17B9.data 15 8 9 source
def mask : Nat := (eval% MaskColumns.widthMask "U(d;z:l_zKhoG4BE_0X9i8(7vE}_j?;XYE~d7IlF_@(7Tk~!!hz1D7}d4ds|rH~CU&xLGWa}YoDZC7x=BK%P!OJ>|7xkH&HPbq<:NU0Pc`f=JRO&1&A&dM@O9")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 15
def result := layer 15 raw offers enormous
theorem broadOK : wideTest 15 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 3 := by decide +kernel
theorem part0 : test raw offers 0 3 = true := P f0
private theorem f3 : F mask raw 3 6 := by decide +kernel
theorem part3 : test raw offers 3 6 = true := P f3
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f3)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B9
