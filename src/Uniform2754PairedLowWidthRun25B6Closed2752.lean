import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 25 8 6 WidthRun25B7.result
def mask : Nat := eval% MaskColumns.decMask "11+/+:P>')O'8//)#/)9+;'8O')+'S<T$$':$8*.8+.@&Q&'&:++'*+'9..&<P'R<%&%P%&%8$O%9g(++')++'8P'R9)''$'$)8#)*9'A*'$9O$<T(#$:(#8/82/)9P)R)/)#)8**22##2#9//)>*#)*9O)*T*#*8##*8O#9..&&..&8QA%&%P$P%$P9%&:%&%9O%;$P$P((%8O$((#++')+'9P?*'$9))*#*8##';$8O$#$8((P;($8#$((##O(O#9&;%&%T9&%;$&O(P((P?(O(8O0%8#(#O(#%(#8%0##(i..&$g&%&Pn(%$;(#$#9i&g$$g(#$((##P(S$##(#9((O;&8%g%8Vg(g(8#%%gOl8(8i(#9O#S(("
def result := mkRes 25 mask raw
theorem ok : Ok 25 mask raw := ok_of 25 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B6
