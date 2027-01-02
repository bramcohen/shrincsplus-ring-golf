import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B6.result
def raw := trimStage Profile17B7.data 9 8 5 source
def mask : Nat := eval% MaskColumns.decMask "+7.++'7O'+'P$'7)''$$#..)#))**#':$$Q*'$$*O$9#7''P#8$$#;--&+&8$&:%Q%'%Oh'7*'$7#&&%&%%(R$%$((#%%(%((iO$($R(m'7)''$$(P8R$*$$#(#))*#**#7'$9#(Q#$(#7$(#(#9$$#;(#<..)1))*7.)9O#))*#)**##11#;))*8P*7#*#R#;V>&:%%(O%&%%/O%:#(#&&%(%$(h%8/%#(Q(%(i//#(k%O;(n'7*'$7(O$9(#$7#$(#7**#;$9(R#;$(T(#E%:((P/%/%#7//#(#j%%(#(j//#(#R(mM8&&%$%$kP(i$%(#(#8((#;%U(#M?%%(8P//"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 9
def result := layer 9 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(9+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 9 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 7 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 7 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (fits0) fits2)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B5
