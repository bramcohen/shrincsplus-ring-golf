import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B7
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun21B8.result
def raw := trimStage Profile28B7.data 21 8 7 source
def mask : Nat := (eval% MaskColumns.widthMask "1O$op61N{Do(nz|j<bV59{jPr!?:XxpPkiPwt0u?L#tFs{*_W8FeY!Eo;X5bf|10_Z5rWo4jZ)5w2o1QxlY?4>+G@FMB%)MEz;va9$mc9q0A$it(dsBd~fi_1TdOf{6ui~@O4cl#`;Xr<}2>@aUJ0P8N}_")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 21
def result := layer 21 raw offers enormous
theorem broadOK : wideTest 21 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 2 := by decide +kernel
theorem part1 : test raw offers 1 2 = true := P f1
private theorem f3 : F mask raw 3 2 := by decide +kernel
theorem part3 : test raw offers 3 2 = true := P f3
private theorem f5 : F mask raw 5 4 := by decide +kernel
theorem part5 : test raw offers 5 4 = true := P f5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (f0) f1) f3) f5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B7
