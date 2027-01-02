import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B6
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B7.result
def raw := trimStage Profile17B7.data 9 8 6 source
def mask : Nat := (eval% MaskColumns.widthMask "r+4;F!y12Sxt#yTUDSJD1Nwlt%0>im^jN`Kqg_*3q59wA(1;Zfb<`yLvES|6t00Lk0>B6JLC7z}7Jz3:PWK|;r6o}:Th|T0IoC<O&mK_6+8@}WkF8|{Yq26ft)mtRMdU55?{@5*9#r_oAhZFfo}RvYnfx:oM5+PY0kH")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 9
def result := layer 9 raw offers enormous
theorem broadOK : wideTest 9 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 3 := by decide +kernel
theorem part0 : test raw offers 0 3 = true := P f0
private theorem f3 : F mask raw 3 6 := by decide +kernel
theorem part3 : test raw offers 3 6 = true := P f3
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f3)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B6
