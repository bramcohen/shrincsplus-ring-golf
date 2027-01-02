import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 27 9 6 WidthRun27B7.result
def mask : Nat := eval% MaskColumns.decMask "11+/+:P>')O'8/8#/)9+;'+'O')+'9P<T$$';$8.8+.E&'&:++'*+'9..&.8&8P'&@%R%P%$O%O%%g++')++'8P+R9)''$'$)8#))*8'+'?*'$9O$'8S$'$8('$:((#/82//)8P)R)/)#):22##2#9//)?#)*9P*T*#*8##P8#9..&.8&8P&.&?%R$O&%%P?%&%9O%<T$$%;(8++')+'9P'R9*''$8))*#)**##'<$'8$#'$9P?#$((##O((O#8&;%&=R%<P(P$$P<P(P((%%0%8(Q((%iQ(#9..&'.&9P&P%i(&%$:(#$((##i&h$%%$#%((##P$%$k#(#9$$#S&<%&<%O%h%%(8%%g%m8((h(h#i(9P00#k(("
def result := mkRes 27 mask raw
theorem ok : Ok 27 mask raw := ok_of 27 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B6
