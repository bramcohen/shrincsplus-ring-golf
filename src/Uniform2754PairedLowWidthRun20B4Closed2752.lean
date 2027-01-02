import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 20 8 4 WidthRun20B5.result
def mask : Nat := (eval% MaskColumns.widthMask "xR}r8|Lg|5Vw0UQ7E|S?qMdeu`0$N~~5stobTfWxz5ym{?(M)%*U7i|3S4N;6fscLV4z(*g_5%5yr%#shLQa(Rh`Ecu|5MoMfPmegMp2_tWTGjrTMu6)7Ter1}|`t@q@h(h$4zQu6{#rFU!wR87S#dx%q$mVCV0mS5ZVty$%_$}PVedI(lRv+!XGWB1ll&B~YGd&UBIQ`qHFKuYe#B|m#>(iQVoUNA=j8M2NBjVZr$~v1|+fhr5eKEXppM8zhf!y:`*W|5B_97pWi=F>`cRJ&0Of3&Eu}2!koiO~Df2A}@xnuS~0encZoJv~bT=:NlCEa*KT;_+1UUeaXUt=+8EY=jN?K_4`Mhd4QF:C62z>{Y3?Hol#n6l_u<w")
def result := mkRes 20 mask raw
theorem ok : Ok 20 mask raw := ok_of 20 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B4
