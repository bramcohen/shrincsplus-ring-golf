import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 18 8 5 WidthRun18B6.result
def mask : Nat := (eval% MaskColumns.widthMask "pRRgj6YQLAP)*Ey6B%RXlrgP4)=B8gOI#}l*:Nt~9i<4Xq^Q%X4N$6ME9gq!|pG)LaGID{6r^b}2Yl^:7%jZm94Q~GFK?hG^P1@MZDl+mI>U933+h|7i$Ku*#<1+GAd>#!r<rLN>ntDqK>Z1UOPnuTjPwray9LWnMIm")
def result := mkRes 18 mask raw
theorem ok : Ok 18 mask raw := ok_of 18 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B5
