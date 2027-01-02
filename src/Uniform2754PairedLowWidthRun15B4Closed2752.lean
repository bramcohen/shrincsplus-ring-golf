import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun15B5.result
def raw := trimStage Profile17B7.data 15 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "3Jmrdww9&tcX@0Pi0-oVTN#%gaoHPDBf?D`}Zh?kSPlGz2hLs6?aT|-!ExPQQ!2LE|0~KZKP-YmiXp~HeY-+ggY()i+NEPrS4%@`@5=C;?AEt%TsF0yVw`r^O3aKdNt*Rw-2QA409cUg25mj{kdMh|IGK&5R;d2)UC+;|=$q&#2GUQD3o`G&6d6fmm%~kxRX@Qm~XY!|Sa4l`jLAo_<zltS>)<P^t%xgr;*IVyYVj9bU#Vk=sWxHDyGM6DUkS|nd`~RCj>=}d;J`XB~#{gKr4E*EV{LC{EEtOh")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 15
def result := layer 15 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(15+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 15 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 2 = true := by decide +kernel
#print axioms fits1
theorem fits3 : MaskColumns.fitsSlice mask raw 3 3 = true := by decide +kernel
#print axioms fits3
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits3 fits6)))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B4
