import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 27 9 4 WidthRun27B5.result
def mask : Nat := (eval% MaskColumns.widthMask "E5;dg1TdzNR%bsOKKdU?bHSzb+S`0W)X4^w1cZlNA#9XYN8oq(|A+3YbOGav$eZ8!hi6Bv9t|A+fsiG1d)49qHzml7:=4|a#ilFH79#hMgo08qIEHPF6i$yWf*^`Zg$=MxI&|$TMbls+5C$@PAe!xx1S#?X!1<G#k#1!mimQiK0:}rum#K*a(l6S#$6Q|+`J>ebeioVs&J%4Ir:*j_WMLK_)H{@AczLUWjrk=7m<YA;(g)<(id!;j?<i4YsJkdXq!>9ssC9fZsw&#uAM3=AJ4V0M~IBo?{f%!i>bxCqh!V8=F313?R@4>60RA1`bEp8~1<ryeJ%@uQ6wA!AKu#uO+7?=enpY5m2DY`>;7L<h!~1Xy)T9Dq{6l>NzL3lBdGcX?Ptt^W:jaN:Q#A3)4W`%f:h@W4rz~3g!m`2{i@vsr)jSj0f!+g%R{ZJ0`USgHF3xP=fFcJ@jY5<v}v0QjSbj")
def result := mkRes 27 mask raw
theorem ok : Ok 27 mask raw := ok_of 27 mask raw (hf := M (M (M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 1)) (K mask raw 6 1)) (K mask raw 7 1)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B4
