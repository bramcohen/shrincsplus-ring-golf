import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun11B5.result
def raw := trimStage Profile17B7.data 11 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "3>$l6BBl*vS9^19X3zr&i6lRxlF2;RpUr8u}Gi8?vb:~:{bv5TblX3FiT>_vN`s1:Kl=hVg=yYv+YyVxjqPEMM|8@(<baZv`K)_AG9UgazRA;al3j=<tzDx;NuU2Lhg)F&MNoJRG:7rFg{uxLIqA)R1yvfo~pSo$*ouW{9_gENswK%kZ0nDx4I*zKHwCO^(C%0#VT<:U&u&0q+<cW5~AG;^$(j2F+o=K;83G(L@eIGFT=*hQe(8?P^(XQ|)~k_3lz^+~H19J3GEoi7sNG0)LOOEn_:@hWsK(;OYG>e>_wdxv)Zi{")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 11
def result := layer 11 raw offers enormous
theorem broadOK : wideTest 11 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 3 := by decide +kernel
theorem part2 : test raw offers 2 3 = true := P f2
private theorem f5 : F mask raw 5 4 := by decide +kernel
theorem part5 : test raw offers 5 4 = true := P f5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B4
