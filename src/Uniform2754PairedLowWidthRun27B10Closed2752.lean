import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 27 9 10 (memo (fastFinish 27))
def mask : Nat := (eval% MaskColumns.widthMask "cIvLJ!+M$x{f!aL~ovMhdbo1^&TuUNuwR+RmqAu``x0W#cDlqBL!W5EX_*VE{BvW}:||UdwYw|1G2;%dJovdAkcgaVc|~qbA*8V6yso~#(c;hg)@E*T4xsV2ajAmEb*m:)Sn#Z)kQovyb}gvN:xMx:!A4y!Z%7w835HWoh+PR~uv_{pO9ZoRLP(E:Q<Wcpv@F=!BHqYQX")
def result := mkRes 27 mask raw
theorem ok : Ok 27 mask raw := ok_of 27 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B10
