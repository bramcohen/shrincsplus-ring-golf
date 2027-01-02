import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 28 9 5 WidthRun28B6.result
def mask : Nat := eval% MaskColumns.decMask "11+/1+9P+R9/+9'/82/8))+A)P''O'+8'R'+'T;.3.+.E&'O&8+8)+'9.;&.&O&'.&9P<V>%+8/++'8P9P'+')'://)#)9*++'<P*R<$'$P$'$9O$S/82/8))P:)/8)#/)928#2#9//))/):O#)8*Q:P8*)*9O*S.;&8V&.&<.O$U<V<%&%P%&%9O%S+8)+'9P'R'+'*'8$'))*#)*9++'?*'$9P8S$$V9((..&<V8%%O%8P$&%S&8S%&%B&&%$Pg%;(j'.mRh$&%%$8'$#$8((..&n#%$$($P9$8%%$#%(9O(($O##&gG%%h%$P#%$(8P%&%k(%(9%%00%0R(i##Q("
def result := mkRes 28 mask raw
theorem ok : Ok 28 mask raw := ok_of 28 mask raw (hf := M (M (M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 1)) (K mask raw 6 1)) (K mask raw 7 1)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B5
