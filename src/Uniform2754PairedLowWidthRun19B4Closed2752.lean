import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 19 8 4 WidthRun19B5.result
def mask : Nat := (eval% MaskColumns.widthMask "5B(jok|%dJdX8;Y`+MbRTUHHhkt(?d>x)m~9Y&$YGxZde)isFVYv#uZPdB$Kd(ew^Lh3)chj=pYvFxbnh#kR&UtOJU`PH|5_nUU(e+=+8`1tO)AO?:4M>UQ:`3P&t@U((^4g^Pm|W:bo~@&RoHG}TBUV}7|<4@Q#k65ZQSbjy%W=|n)_W7Q2|Do<>J|L<|#4*Vvz_35e8sBiz#N)KB:r3pBAP{kWy7r(NKI?>lB7zQwYM0s@g|v*FO34ms=!G6|%CfL7cxj9oVC+4d3}$_{P6qaV;nN!7EJ4Us8V:TlMa*=Q)_5uVbAw~1uxX66y<MWcER&?A")
def result := mkRes 19 mask raw
theorem ok : Ok 19 mask raw := ok_of 19 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 2)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B4
