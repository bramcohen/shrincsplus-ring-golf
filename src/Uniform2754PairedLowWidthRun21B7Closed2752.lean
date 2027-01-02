import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 21 8 7 WidthRun21B8.result
def mask : Nat := (eval% MaskColumns.widthMask "1O$op61N{Do(nz|j<bV59{jPr!?:XxpPkiPwt0u?L#tFs{*_W8FeY!Eo;X5bf|10_Z5rWo4jZ)5w2o1QxlY?4>+G@FMB%)MEz;va9$mc9q0A$it(dsBd~fi_1TdOf{6ui~@O4cl#`;Xr<}2>@aUJ0P8N}_")
def result := mkRes 21 mask raw
theorem ok : Ok 21 mask raw := ok_of 21 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 2)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B7
