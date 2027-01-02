import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 22 8 7 WidthRun22B8.result
def mask : Nat := (eval% MaskColumns.widthMask "1Ok?`i|}e=$7LTaSU2$uvk9fRU7*k9b>|TV|NtrTn<r^%5C*}d$>Dne`JxVmuu9pf3PDt)2i#2bSIfA+s=vHMH&+HuJ_cc1>*=Nb{6tWmGB!{1gZ~Srh?G7Kq5;>AX*j$?g$9g@ktN*&)3DR?w;VQw*Jqk")
def result := mkRes 22 mask raw
theorem ok : Ok 22 mask raw := ok_of 22 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 2)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B7
