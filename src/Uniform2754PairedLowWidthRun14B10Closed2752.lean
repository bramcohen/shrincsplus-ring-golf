import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 14)
def raw := trimStage Profile17B9.data 14 8 10 source
def mask : Nat := eval% MaskColumns.decMask "'7)''$'*P8$7O$*$$($#))*#*7##''$8($Q#$#8$$($(S##R(#<&&%'&&%$(P&%8(%7$%h(#''$#$((h%:((Ph%(i%/(7j%%(m(m''$*$$($#$:((P##((#7**O:$$($((R##(#8((O:V>))*#)**R9O**h*#A*7#*R#<VG&%9($#%S(P(8iP#(jP8S#(j((mV>''$#$$((#$9((#P##(#A$$(#(Q((#;(#M#%%((/(Q/O7P((h:V/U(#Ms#$kP(#r>(nMA//T(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 14
def result := layer 14 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(14+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 14 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 9 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 9 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (fits0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B10
