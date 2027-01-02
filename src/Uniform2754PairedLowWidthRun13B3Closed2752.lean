import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 13 8 3 WidthRun13B4.result
def mask : Nat := (eval% MaskColumns.widthMask "5ava`R~Qtl$=`Cf!t=Gc1@bf0}eyJ|=`oD5ftjSbCwf*n(&Kc=mkA3n(slc{e8o>wU?@A0u_q?V5gV}OKNu:VX0)5}xq6~2K71yH2s}pXb66qvSMl0={+^BR(_aS:MSvpAjTs3e93Py^>6HaI!o5^J;7Sxm^qS?p#{xk}7lcBu4dAPSip=LX*SXeu%8&X2#E6")
def result := mkRes 13 mask raw
theorem ok : Ok 13 mask raw := ok_of 13 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B3
