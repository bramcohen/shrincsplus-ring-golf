import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 21 8 4 WidthRun21B5.result
def mask : Nat := eval% MaskColumns.decMask "11+/1+8'P;'++')+'9/4/#/)9+;'8O')+'S:$$R$Q'$$O$##33.+.8&&P9&8..&'.&8%++'*+''$$..&&.&8%P'P%$.&:%g..&%&%P&&%Og(#++')+'9P'U)''$8//)#)*)*#++':$$P*'$9''$$P(#T#R$#944/2/)94//)R//)#P**25##2#9//))/))**P#)**##/)**R)O#)#T*i..&&.&9Z8%8P$&%&$$P9%8P%&%%$$&&%:(#P$&$R$$%((g11')+'9P'P$'++'*'$9))*#)#*##++'8$'$$''$#O$##P$U#$#(P$(P9..&9%8V&&%:((P(&$S:R(%(h%%(%O#8&&(#%i%%##(l$.&&$$i.%P&.%(&$$g''$#$#(##..g&$j$#%#(gP(R%%##$#9%$o%&%i&Q%((&&$g((##O(#%iOh(R(h9&%##(QiR$("
def result := mkRes 21 mask raw
theorem ok : Ok 21 mask raw := ok_of 21 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B4
