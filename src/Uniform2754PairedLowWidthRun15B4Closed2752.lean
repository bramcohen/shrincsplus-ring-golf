import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun15B5.result
def raw := trimStage Profile17B7.data 15 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "3Jmrdww9&tcX@0Pi0:oVTN#%gaoHPDBf?D`}Zh?kSPlGz2hLs6?aT|:!ExPQQ!2LE|0~KZKP:YmiXp~HeY:+ggY()i+NEPrS4%@`@5=C;?AEt%TsF0yVw`r^O3aKdNt*Rw:2QA409cUg25mj{kdMh|IGK&5R;d2)UC+;|=$q&#2GUQD3o`G&6d6fmm%~kxRX@Qm~XY!|Sa4l`jLAo_<zltS>)<P^t%xgr;*IVyYVj9bU#Vk=sWxHDyGM6DUkS|nd`~RCj>=}d;J`XB~#{gKr4E*EV{LC{EEtOh")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 15
def result := layer 15 raw offers enormous
theorem broadOK : wideTest 15 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 2 := by decide +kernel
theorem part1 : test raw offers 1 2 = true := P f1
private theorem f3 : F mask raw 3 3 := by decide +kernel
theorem part3 : test raw offers 3 3 = true := P f3
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (f0) f1) f3) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B4
