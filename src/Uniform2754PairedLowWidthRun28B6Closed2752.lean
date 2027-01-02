import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 28 9 6 WidthRun28B7.result
def mask : Nat := eval% MaskColumns.decMask "11+/+:P>')O'8/8#/)9+;'+9')+'9P<U$';$8.8+.E&'.&9++'*+'9..&.8&8P'&@%R%O&%$O%O%%g++')++'8P+R9)'9$)8#)8**++'?*'$9O$'8S$'$8('$:((#/82//)8P)R)/)#):22##2#9//))/)<#)*9P9R*#)**##P9#8..&.8&8P&RB$P%%P?%O%8O%&U%&%%$$&%:(8++')+'9P'R9*''$8))*#)**##'@$#'$9P$U#$$(##$$(($(#8&.&B%Q%<P(P$$P<P(P((%;(R(%(hOg8h.g'.iP&Rh(&g$:#$((##i&i8$#%(9P$%$R(#$#9$$##(Q&D%%&%h%%(8%%(#%q$g(h#8P(0S##(i(("
def result := mkRes 28 mask raw
theorem ok : Ok 28 mask raw := ok_of 28 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B6
