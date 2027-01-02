import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 20 8 3 WidthRun20B4.result
def mask : Nat := (eval% MaskColumns.widthMask "S$rh8AiHk1T6`&dVPHn#`DUNNwp>)G^uIS3ioDsAr:R*jo(8i!PZLt#JY1iQANbveM3aS3$|k?Vt7@F*mp_0DH&z++)4`uE*6592>FfB=t*N$YEsG)lsp=z_D;2d~7KrYHq^g^`(h1#wdAYGp3XjQlcm*l{0kmSrW6PF2rpKM#BYYrXF5(?%")
def result := mkRes 20 mask raw
theorem ok : Ok 20 mask raw := ok_of 20 mask raw (hf := M (M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 3)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B3
