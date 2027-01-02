import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B2
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun27B3.result
def raw := trimStage Profile28B7.data 27 9 2 source
def mask : Nat := (eval% MaskColumns.widthMask "R1F%ghlmefDaW4B=nsdb@bv}W4l*jl^S=I7A*7z^y@D^XW?HN~9SO=I+I34ZN+uM_YpCFu?1a%?!iWNvyy4+&p}d^Mv%):BY)H#Wge4%=N^F_CcO%k")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 27
def result := layer 27 raw offers enormous
theorem broadOK : wideTest 27 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 4 := by decide +kernel
theorem part0 : test raw offers 0 4 = true := P f0
private theorem f4 : F mask raw 4 5 := by decide +kernel
theorem part4 : test raw offers 4 5 = true := P f4
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f4)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B2
