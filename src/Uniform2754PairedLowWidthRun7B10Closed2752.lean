import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B10
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 7)
def raw := trimStage Profile17B9.data 7 8 10 source
def mask : Nat := eval% MaskColumns.decMask "''$)$'$$#P'$$(O$$(*O#8))*#*#9$$($((S#(#9((#<$U?&&%$%%(g%;#(P(9h$$(#(i%0(9Q%g;(#=V?$$(*($S$((P((#<**T((#(UM@))*#*R*9Q**l?*UMC%%0%0$Q0(0((P00lW(T(|B$$(#$(S8#9((l?(mMC00#(S#MMM#$g<(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 7
def result := layer 7 raw offers enormous
theorem broadOK : wideTest 7 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B10
