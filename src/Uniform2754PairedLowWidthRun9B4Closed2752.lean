import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 9 8 4 WidthRun9B5.result
def mask : Nat := eval% MaskColumns.decMask "+8/++''$O'++'S)''$$#//)#)**##+':$$Q*'$$##''$9#R#$#9$$#<..&'&9$.&:%%$&&%$&%%g'8*'$$g&&%&%%((Q$%((g%%($((h&O(j%(l+'')''$$#''$'U*$$(##))*#*#9''$9S#$#9$$#(#T#(Q(#=//)2)8**P8*8#))*#)#*g22#<))*9Q*##*i*P;V?&&%&8%%(Q%%0$#&%%$%$(g&&%#%(P%%0%OhO(#%i%0l%%T(m'8*'$8(O$$P##P#$#9**##*Q'$$($Q$$##(R(l(U?&%:((#%%0%0(#8O##(iW0#(#TE(Uo&%$%((P%$(Oq$(O;%%O(Q((l(mH%%((0S##(Q((O;W"
def result := mkRes 9 mask raw
theorem ok : Ok 9 mask raw := ok_of 9 mask raw (hf := M (K mask raw 0 2) (K mask raw 2 7))
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B4
