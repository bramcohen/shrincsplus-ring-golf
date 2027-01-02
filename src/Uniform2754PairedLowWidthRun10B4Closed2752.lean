import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B5.result
def raw := trimStage Profile17B7.data 10 8 4 source
def mask : Nat := eval% MaskColumns.decMask "1++/++''$++'++'S)''$$#//)#)*)*#++'9$$Q*'$$##''$9#R*$#Q$#<..&'&9$P9%%$&&%'&%%g'8*'$$(#&&%&%8gP$&i&%($%(hO$(%i%%l++')''$$(';O#O$*$$(##))*#*#9''$9(R#$#9$$#((T#S(l//)2)8**P9*8))*#)**g22#<))**)**Q##*i)*T*P;*#=&;%%(O%O%%$Q$%$(gP#%(Q%9$#Q((%i%0#(#R%g(Q(m++'*'$8(''$$P(#P#$#h**##*#9''$8(P$$##(iQ;$(Tn&&%9((#%%0O0#8O#((#R(#T#(U<(#^?h$%$$T((i(#j$$#<h#j((uH&%((%(P%%#((#9((#<V0("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem broadOK : wideTest 10 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 4 := by decide +kernel
theorem part2 : test raw offers 2 4 = true := P f2
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B4
