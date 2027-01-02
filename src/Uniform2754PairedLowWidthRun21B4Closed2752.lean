import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun21B5.result
def raw := trimStage Profile28B7.data 21 8 4 source
def mask : Nat := eval% MaskColumns.decMask "11+/1+8'P;'++')+'9/4/#/)9+;'8O')+'S:$$R$Q'$$O$##33.+.8&&P9&8..&'.&8%++'*+''$$..&&.&8%P'P%$.&:%g..&%&%P&&%Og(#++')+'9P'U)''$8//)#)*)*#++':$$P*'$9''$$P(#T#R$#944/2/)94//)R//)#P**25##2#9//))/))**P#)**##/)**R)O#)#T*i..&&.&9Z8%8P$&%&$$P9%8P%&%%$$&&%:(#P$&$R$$%((g11')+'9P'P$'++'*'$9))*#)#*##++'8$'$$''$#O$##P$U#$#(P$(P9..&9%8V&&%:((P(&$S:R(%(h%%(%O#8&&(#%i%%##(l$.&&$$i.%P&.%(&$$g''$#$#(##..g&$j$#%#(gP(R%%##$#9%$o%&%i&Q%((&&$g((##O(#%iOh(R(h9&%##(QiR$("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 21
def result := layer 21 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(21+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 21 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 1 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true := by decide +kernel
#print axioms fits1
theorem part1 : test raw offers 1 1 = true :=
  MaskColumns.slice_of_fits fits1 (by decide)
#print axioms part1
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 2 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 1 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 1 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem fits5 : MaskColumns.fitsSlice mask raw 5 2 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 2 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem fits7 : MaskColumns.fitsSlice mask raw 7 2 = true := by decide +kernel
#print axioms fits7
theorem part7 : test raw offers 7 2 = true :=
  MaskColumns.slice_of_fits fits7 (by decide)
#print axioms part7
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits1) fits2) fits4) fits5) fits7)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B4
