import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 23 8 4 WidthRun23B5.result
def mask : Nat := (eval% MaskColumns.widthMask "2Z~M2AWg^~u^%DbJHn6(@z>y0>~nBi_(MRJSe_aO|`?hXsn#@I?sJ:YL50hBg|@7#f^T$`;m>7{RR*hZ{vFQLuzl}wrHV?I}T0mYooc^mKF@5r)Mi!ol*):6=T=fT?0TLWSKi^U#d~!<N&TJRYo9}T3$Tze@iysKkOp2#_4{49M5R1twRzKh*!Hoj<JF9)Wsu3OCdZui$>{NY!O_E*H}}CpWJthqrMtEg&~ya(?G9kIWgT=2G=~sN~VoZ|$$S<u|%}S:#dr_f7VhT)%jEz)i~t~_fD:V#+3!fT)`qhqA1gUw49S>SnL|O!V+0aME5(q<$)ecX`?NwORwkNsu8C2$3r%kFr4O_wL}MUa8~ul>sP}RQKgx|R!myqqY;:tj_<9AvE>F<QF`Y=`>aB|V0")
def result := mkRes 23 mask raw
theorem ok : Ok 23 mask raw := ok_of 23 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B4
