import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 20 8 7 WidthRun20B8.result
def mask : Nat := (eval% MaskColumns.widthMask "1O$o!lb>o0_61DG#W%&uXb@$B1jzxLMD(1}4vcaT7+o6jzdm?=kwCM2Cy5`WiZ$EGkry(o)nS:yMj#&cr1=<%T7D^eoBcd~*qY_Oe+KmFnH=h9rc2}`R8c7=+hVaN=kN`^>A#WM9{}v9PaMk3zxw%t9zI7")
def result := mkRes 20 mask raw
theorem ok : Ok 20 mask raw := ok_of 20 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B7
