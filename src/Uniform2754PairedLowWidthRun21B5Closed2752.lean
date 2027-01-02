import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 21 8 5 WidthRun21B6.result
def mask : Nat := (eval% MaskColumns.widthMask "O7(9n^k?)vGtcuv%cGGm<!OpLN@_d=Qg3fMqry&w_`ejsk@Dwiw=Tutp&kC^=BaDAOXn!R3CA_oqjNgti={_y9lDjnipI=uKcWp0tB)y_L)o~Pm2jx^&9Z`4w_EOa8`5|wkja)odDC9H7a:+sR6qxf$oGEX>bt4AyvVN0JC6sNuln")
def result := mkRes 21 mask raw
theorem ok : Ok 21 mask raw := ok_of 21 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B5
