import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 8 8 6 WidthRun8B7.result
def mask : Nat := (eval% MaskColumns.widthMask "lW0zBnVv9`@j0ohd)3pbb0PFGcgmUnST<6mlK5}%K<%%M!adh5!s}CID0{6jK#35F{3LOEjB@Uyu=8h+~JztMPZ_c@VLX!@jZ!Y|NdP(<<Ur2&Fjj+&p5m!}%rea$D*JDPuJadzW~i*AyP=3sPt?dH;ci9X:L+fTWfa#kZy0k{&TSZybT76@jVAaMnQ6UzP%|V=%1^O!bKB|?X&0=+&mvpQ3R(Vj_d")
def result := mkRes 8 mask raw
theorem ok : Ok 8 mask raw := ok_of 8 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B6
