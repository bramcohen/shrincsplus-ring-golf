import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 15 8 4 WidthRun15B5.result
def mask : Nat := eval% MaskColumns.decMask "11+/+8''1+:'8++')+'8$//)#/))**++''+'8$P)'8$O'$''$$*#O'$P##''$8#9.8+..&8O&..&8%P'&&%%$++'*'$'$$..&9%%Q$&$%g&&%8$((#P$&i&%((%i++')'9$P:$$''$*'$8#))*#)**##''$''$8Q#P#Q8(#R#$#9$$##(Q//)2/))*)P)Q*P#)**##22##2#9//)8*8#))*#)#*gP8#9O##R**O;..&:%%S%8&&%%&%%$(P$&$%(Q&&%%$Q$%$$g&%(%%(hP(%i%%g(Q++')'8$$P:O''$#'$$##))*#*#9''$$'$$R#$#9'$((R$$##(U;&&%&&%8(P:((%%0$%((g&&$#R%%0%O#Q(#%i%0#<%%l((l..&$h$$.h&$h&&$#%#h$$##$#9&&$$g(i##(jU$(O;(#=&&%%&$(S%(P%%##(#9a0O;((U"
def result := mkRes 15 mask raw
theorem ok : Ok 15 mask raw := ok_of 15 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B4
