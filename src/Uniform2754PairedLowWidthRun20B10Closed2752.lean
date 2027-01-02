import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 20 8 10 (memo (fastFinish 20))
def mask : Nat := (eval% MaskColumns.widthMask "1k{QWQ`=M|TLy{&g;6XDMS6rK9ZmOm2CvRnD!(jpr:@NKopreZjC7=O;nUdrn^igVEgF<m!aYvEh8OJ6PFq5zLF5Ph4<}_2hv~FW~mQ3IkWvYHjf$tk{jlk;56IhsrYt<5YN?YYsc^T&24b^7kwj=<I9l&*dc!Y;Ry2^1F&2")
def result := mkRes 20 mask raw
theorem ok : Ok 20 mask raw := ok_of 20 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B10
