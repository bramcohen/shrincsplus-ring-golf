import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 19)
def raw := trimStage Profile28B9.data 19 8 10 source
def mask : Nat := eval% MaskColumns.decMask "++')''$'$';R$*$9#))*#)**##''$'$'$$Q#$8##$;#8'O#$#9$$#<&8'&&%%$O%&R%O$%%(g''$#$8(#&&%9($(P(%((g%%($((hP#(i((l''$*$9Q9($($$(#$(#8**##*#9$$($8S#(#Q(#<V?))*#)*8Q*R**##*#B))*8Q**#<VH&&%;(S0O%%((%$#(#P#%((gO0%8#(P(#(i00#(j%(l(m''$*$8(Q9(O$$(#$#B$$(($(P((#<VH%%0%8(gQ00#O00##(i(U0O(#:nMk$(%((Q(($(#8((l?%(O(QMt(#((P00#O#K("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 19
def result := layer 19 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(19+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 19 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 4 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 4 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits4 : MaskColumns.fitsSlice mask raw 4 5 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 5 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (fits0) fits4)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B10
