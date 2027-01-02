import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 25 8 5 WidthRun25B6.result
def mask : Nat := (eval% MaskColumns.widthMask "J@h|X<r>_6Kc~>J;~}{aXfhUvxF|#<ZN!$+bQoId:a{vIzUE2!cv*}4LeZZq+YIIRJ^:Gz8L0?$yeLt$9JxV??j_%eC:lQ%r{0&qGs|_5)?eTWa%>C+R8>CI9P41H=B{5Qln`HzzuDL=s`R6=LN?<Gy&(E<`CPiC^lz=b|DO;ZdHsU)F}AkVlFb%dtF`Z;LWeM+u=k$uF}$vcBw:f2hiW4_ipGaYULfAf24;I*`Ci~8nHIU!lCb3$6fd2ljSTv$ZcTOh:*^>rROih{EOovs@I@I+JtAhAKi?c#N")
def result := mkRes 25 mask raw
theorem ok : Ok 25 mask raw := ok_of 25 mask raw (hf := M (M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 1)) (K mask raw 6 1)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B5
