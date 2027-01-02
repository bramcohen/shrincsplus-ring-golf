import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 18 8 4 WidthRun18B5.result
def mask : Nat := eval% MaskColumns.decMask "11+/+9'P:''++')+'8$//)#/))**++'++'8$P)P$Q9$$#P$'$$*#''$Q##3..+..&8.;R&'&8%%++'*+''$$..&;%P$&%&g&&%&O%$(P$&$%(Pg%((g++')+'8$P'R'8*'$8(//)#)**##++'9$$(''$*'$$##P9(R($#Q$(P9/82/)9O))U#)*)**22##2#9//):**))*#)**gP*U#*#9)*#S..&&.&8%Q:%&&%O%8$..&$P$$&;%%(O%$&$%(Q8$((#P(%((g&%(Oi++')+''$$P:O''$*'$$(())*#)#*##+''$'$8(''$#$($##P8((Q(#$#9$$##(Q..%&8%%$&&P%8(P8$((#P#%($gP9((Q(%((g%%((0#9PkOg;g&$.%%$$P%hOg$#%($##$'(#$#9h$%$$O%%(#$#9iT##(Q$(l&8%&g((O%R#O(g#9%%Tg((%(Pg##(kO;%(T("
def result := mkRes 18 mask raw
theorem ok : Ok 18 mask raw := ok_of 18 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B4
