import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 22 8 6 WidthRun22B7.result
def mask : Nat := (eval% MaskColumns.widthMask "6}4W8#Vj`?{!ZW6K=RtHd@!kttZORA:`UtVQ3HtuX1Kx=6Ma6hs{3OE60x4v%rPIlu4|m|vc*{2:*sT(w>_mMtX(vNdL|~IUFZaj8+hQ4nv<^S#TPF_a@yl{a!gi_skNr%!*Jz~(}Q_V42_r2qR72ZiV`gfybu;K:?cj^::g^x$Yotfz;BG=ki2NXKCxR~M21juU^YJol~bsi+lb3aC}Zo")
def result := mkRes 22 mask raw
theorem ok : Ok 22 mask raw := ok_of 22 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B6
