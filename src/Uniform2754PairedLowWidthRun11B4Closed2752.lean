import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 11 8 4 WidthRun11B5.result
def mask : Nat := (eval% MaskColumns.widthMask "3>$l6BBl*vS9^19X3zr&i6lRxlF2;RpUr8u}Gi8?vb:~:{bv5TblX3FiT>_vN`s1:Kl=hVg=yYv+YyVxjqPEMM|8@(<baZv`K)_AG9UgazRA;al3j=<tzDx;NuU2Lhg)F&MNoJRG:7rFg{uxLIqA)R1yvfo~pSo$*ouW{9_gENswK%kZ0nDx4I*zKHwCO^(C%0#VT<:U&u&0q+<cW5~AG;^$(j2F+o=K;83G(L@eIGFT=*hQe(8?P^(XQ|)~k_3lz^+~H19J3GEoi7sNG0)LOOEn_:@hWsK(;OYG>e>_wdxv)Zi{")
def result := mkRes 11 mask raw
theorem ok : Ok 11 mask raw := ok_of 11 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B4
