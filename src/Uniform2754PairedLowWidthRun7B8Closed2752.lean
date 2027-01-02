import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 7 8 8 WidthRun7B9.result
def mask : Nat := (eval% MaskColumns.widthMask "2h4B0J%JmW(dWo3_eNeePim@CeO{GC:URcfb>sTAI@6vg7QZwmLX?9B)L_+;>:8:;kFskA`Xpp*5%Ap8p9XciW#TtSjG*}N9B+aXL<GS*:*<FpK%kq_#:RRauS(iyJKK|XoK1v^|b")
def result := mkRes 7 mask raw
theorem ok : Ok 7 mask raw := ok_of 7 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B8
