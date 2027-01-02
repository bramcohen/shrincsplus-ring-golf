import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 22 8 9 WidthRun22B10.result
def mask : Nat := (eval% MaskColumns.widthMask "1rW{T1YMnW`2Iz@}Re7%LSH+!(OZj}gL`mJ|lT)48<ZxFuwXk:K<Ax#rTS!gDxJYjTFA&Fx4ub83uZ2vRt=y}ybB+B*2qxjDf8gRrsI;=xF;=jKG}|<ZT3C:k+%lXOoc<C5@GSbl}K(PR_>5)=x+MfFSsZ40l0Iu!A9$2q7g")
def result := mkRes 22 mask raw
theorem ok : Ok 22 mask raw := ok_of 22 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B9
