import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 15 8 4 WidthRun15B5.result
def mask : Nat := (eval% MaskColumns.widthMask "3Jmrdww9&tcX@0Pi0:oVTN#%gaoHPDBf?D`}Zh?kSPlGz2hLs6?aT|:!ExPQQ!2LE|0~KZKP:YmiXp~HeY:+ggY()i+NEPrS4%@`@5=C;?AEt%TsF0yVw`r^O3aKdNt*Rw:2QA409cUg25mj{kdMh|IGK&5R;d2)UC+;|=$q&#2GUQD3o`G&6d6fmm%~kxRX@Qm~XY!|Sa4l`jLAo_<zltS>)<P^t%xgr;*IVyYVj9bU#Vk=sWxHDyGM6DUkS|nd`~RCj>=}d;J`XB~#{gKr4E*EV{LC{EEtOh")
def result := mkRes 15 mask raw
theorem ok : Ok 15 mask raw := ok_of 15 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B4
