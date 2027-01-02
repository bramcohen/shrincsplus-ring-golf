import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 22 8 4 WidthRun22B5.result
def mask : Nat := (eval% MaskColumns.widthMask "FpT%%yi<N;fD<g4!+0:(L^>1p4zvBNy`|EHvj=1>W;vwE61&Gmu*$3P46h4l5BrYoEa#UKEZtFS*u{frGfpn5Xqt~@13jhK|xeSWdKow6K^u)V!e$$9=y+@6G1!KfM{v8!OLcbD@VlzT+TXM&!`8):KT6kx:pDz`D!|$e`Nm>YS?ly(X>b)Z_%MDDJsw#q2W`0s>WAH#gC3W:j|=NkL9!NRR`aHuBRZ;s=>$=*{fSUCwSo9);t2o$^C<=1t*;q8GhsDvk3r)Ggoup6#MyUzH`OVxxO>1!)lYsEo`G}Jf#v2qt):o@`TpV4q!_TZqX}r#R4Q9WhhNLiKEkA)x!!LNd)2SJre<<y*Niiu_*0<*|#OX2R!")
def result := mkRes 22 mask raw
theorem ok : Ok 22 mask raw := ok_of 22 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B4
