import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun11B7.result
def raw := trimStage Profile17B7.data 11 8 6 source
def mask : Nat := eval% MaskColumns.decMask "+7.++'7O'+'P$'7)''$'*..)#))**#':$$Q*'$R$8#7R*P$$#;--&'&8$-&9%O&&%'P$('7*'$7#&&%&%&%$(P$%h(#%%/%(jO$($(Q(m'7)''$7P8O(O$*$$((#))*#**#7'$9#(Q#$(#7$$#(#9P#(Q(#<..)1)7**.)9*7))*#)**#?))*8P*7#*#R#;V>&:%%$O%&%P(%:((#&&%(%$(h%:#(P$(%(i%/#(kP;(n'7*''$$(O$$'$7#$7#$$#7**#;'$8(P$$##(#Q(O:(#E%:((P/P#P/#(7i%%(#(j%/#(#j/(hM=&&%$%$kR##$%(#(#8((#;%%(#(Q(~@%%(8Q/#O#9(#D("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 11
def result := layer 11 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(11+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 11 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 4 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 4 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 3 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits2) fits6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B6
