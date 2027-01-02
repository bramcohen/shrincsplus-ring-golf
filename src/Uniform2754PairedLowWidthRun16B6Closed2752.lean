import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 16 8 6 WidthRun16B7.result
def mask : Nat := (eval% MaskColumns.widthMask "4)=!2{>0hhW0VmC5YD1hi}J~?xb2^xL!:T|R!?Cs~@K5+(uKK!lmXR5ic|Sl5#`A`8!bMQ@hpDmCw>oML06p5:EJSJodg$V=DPu85n^_uB*8%?de*S2)rHG$|wp#QE`@A?eqfzuK*g)$GJR2?pkp@5b_u!0OY9oT!$YU~J%;b`)9iS9lO%!o0r>nbJ")
def result := mkRes 16 mask raw
theorem ok : Ok 16 mask raw := ok_of 16 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B6
