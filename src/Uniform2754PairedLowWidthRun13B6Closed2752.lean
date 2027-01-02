import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B6
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun13B7.result
def raw := trimStage Profile17B7.data 13 8 6 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'8P9R')''$'$//)#)8**+':$'$P*P$#''$'$$#R9#8$$(*(#9..&+&.&8P;%&8'O%%$'8*'$8(&;%%$O%$&%h&%9g(Q(%((g%%(8i'8)''$'$P9$8O$*$$($#))*#**#8''$9($Q#P##$$($((#R#(#9((#<//)2)9*P:**))*#)*8##2#<)8*)*8P*#*#9*8U#<*#=&;%&%O%Q%$P9($#P(%$((O%:P%8(%((gO(9hP#(i((l'8)''$8P$'$R$#$$(##**##*#9''$9(O$$(#(#9O#T(OD&&%90%(%;((#O(9#8P#(iP9R#k(#=Vq$g$$(P8$h$g#(#9((#<n((g;VH%%0(%(R(9P((#<X"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 13
def result := layer 13 raw offers enormous
theorem broadOK : wideTest 13 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 3 := by decide +kernel
theorem part2 : test raw offers 2 3 = true := P f2
private theorem f5 : F mask raw 5 4 := by decide +kernel
theorem part5 : test raw offers 5 4 = true := P f5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B6
