import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B9
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun14B10.result
def raw := trimStage Profile17B9.data 14 8 9 source
def mask : Nat := eval% MaskColumns.decMask "++')'9$P9$O''$*P$#)8#)**##''$'8$$Q*'$$##$;#8'O#$#9$$#<&8'&&%&$P9%%P%$%%(g''$#$8(#&&%9(gO$(%((g%%($((hP#(i((l''$)$9Q9(O$$(#O#8**##*#9$$($8S#(#Q(#<V?)8#)*8Q*R*)*#*#B))*8Q**#<VH&&%;(S($#%%((0(hO$#%S0%0S(#(i0(lV?''$*$8(Q9(O$$(#$#:*#<$$(8Q((#<VH%%0%8#gO(00(#800#<(U0UnMk$(%(R(($Q((l?((TMtO(Q00"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 14
def result := layer 14 raw offers enormous
theorem broadOK : wideTest 14 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 4 := by decide +kernel
theorem part0 : test raw offers 0 4 = true := P f0
private theorem f4 : F mask raw 4 5 := by decide +kernel
theorem part4 : test raw offers 4 5 = true := P f4
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f4)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B9
