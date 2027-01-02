import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 25 8 9 WidthRun25B10.result
def mask : Nat := (eval% MaskColumns.widthMask "2eFu|I~5H~cr>*Ua1:0<zpV4u)dKfRV7cRM*ryk|Jy&J7CX!F!Li_SgWM#a0&PC?UFel7VUNI}0IHU%2LS&Qe<u1X|sQa$WL#COOlifjFQ+A!RMLgw&(P:5f%CKt=i<2?1+DsX!a}SqY(7cSyi@PoKYxq(8`U&Pn}#`+ukcce8L5n_DyCEzQUvyb|v%UODa8alDWN<})wms")
def result := mkRes 25 mask raw
theorem ok : Ok 25 mask raw := ok_of 25 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 3)) (K mask raw 4 3)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B9
