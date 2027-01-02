import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 28 9 4 WidthRun28B5.result
def mask : Nat := (eval% MaskColumns.widthMask "_y@8fDCJ7`A@;~ZQBw7Yh>T_^eD%sU*Vhk4g4{2HQQ94D7dC>2oT&tEKI?vjyr9BI{$4G0`ttAt<ej_gU>=E_|7{D{JANd;hg;aeTg7r@*PLG>c0n<;GfLs&WmaC%JMFE`mm$q:l+5c`xwOc>>p9)~!tCM`swlgjTkx$^r@;kw(!2(DF6V61uik`ajZv$d?e)2VaL^j=+UWq6nW_+QW#IoV;rZO#CN}gq|$s}0{7a`wF%*$fTUgdUuP9(x*2jEiX!lrb}<%GV1+Z1NKA?T2l6d8rnp)=k%F>OPa2MwhNQDTN4pS;<EN8KF3W0E*CWGNX&UTj!Cm7?Y2KUmQm&pQ`E`uyxWz(yqKI4$Z}?pTvE+oeM8L8rfzi<UQ$):{eb^@DWbA8EvPhdJjW~6;&N$x$VH2F@9T:Tg7U@$5@K7SjWSgoy0ZADF")
def result := mkRes 28 mask raw
theorem ok : Ok 28 mask raw := ok_of 28 mask raw (hf := M (M (M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 1)) (K mask raw 6 1)) (K mask raw 7 1)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B4
