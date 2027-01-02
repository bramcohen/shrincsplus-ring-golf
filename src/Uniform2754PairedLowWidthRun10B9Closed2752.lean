import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B10.result
def raw := trimStage Profile17B9.data 10 8 9 source
def mask : Nat := eval% MaskColumns.decMask "++')''$'*':$$#O$*$$(O))*#)**##''$'$$#R#$#8$$#$#T;$#<&7'&&%$(O%&%Q%7$%$#(#''$#$((h%9h(Pi(i%/#(k%n(n''$*$$#$O$9#(#$$##((#7**O:$$($((R##(#8(#<V>))*#)**R8#7**h*#A*7#*Sh:*nG&%9($#%:#(P(8iP#(j%/(8Rm(nV>''$*$$(O$9(#Q##(#A$$T(#^G%%(8P//#(#Q(#<((U#M|#kR#j(m>~J/(T("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(10+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 10 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B9
