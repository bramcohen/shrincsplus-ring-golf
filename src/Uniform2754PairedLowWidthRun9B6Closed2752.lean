import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 9 8 6 WidthRun9B7.result
def mask : Nat := (eval% MaskColumns.widthMask "r+4;F!y12Sxt#yTUDSJD1Nwlt%0>im^jN`Kqg_*3q59wA(1;Zfb<`yLvES|6t00Lk0>B6JLC7z}7Jz3:PWK|;r6o}:Th|T0IoC<O&mK_6+8@}WkF8|{Yq26ft)mtRMdU55?{@5*9#r_oAhZFfo}RvYnfx:oM5+PY0kH")
def result := mkRes 9 mask raw
theorem ok : Ok 9 mask raw := ok_of 9 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B6
