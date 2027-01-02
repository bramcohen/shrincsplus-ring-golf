import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun28B5.result
def raw := trimStage Profile28B7.data 28 9 4 source
def mask : Nat := (eval% MaskColumns.widthMask "_y@8fDCJ7`A@;~ZQBw7Yh>T_^eD%sU*Vhk4g4{2HQQ94D7dC>2oT&tEKI?vjyr9BI{$4G0`ttAt<ej_gU>=E_|7{D{JANd;hg;aeTg7r@*PLG>c0n<;GfLs&WmaC%JMFE`mm$q:l+5c`xwOc>>p9)~!tCM`swlgjTkx$^r@;kw(!2(DF6V61uik`ajZv$d?e)2VaL^j=+UWq6nW_+QW#IoV;rZO#CN}gq|$s}0{7a`wF%*$fTUgdUuP9(x*2jEiX!lrb}<%GV1+Z1NKA?T2l6d8rnp)=k%F>OPa2MwhNQDTN4pS;<EN8KF3W0E*CWGNX&UTj!Cm7?Y2KUmQm&pQ`E`uyxWz(yqKI4$Z}?pTvE+oeM8L8rfzi<UQ$):{eb^@DWbA8EvPhdJjW~6;&N$x$VH2F@9T:Tg7U@$5@K7SjWSgoy0ZADF")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 28
def result := layer 28 raw offers enormous
theorem broadOK : wideTest 28 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 1 := by decide +kernel
theorem part1 : test raw offers 1 1 = true := P f1
private theorem f2 : F mask raw 2 2 := by decide +kernel
theorem part2 : test raw offers 2 2 = true := P f2
private theorem f4 : F mask raw 4 1 := by decide +kernel
theorem part4 : test raw offers 4 1 = true := P f4
private theorem f5 : F mask raw 5 1 := by decide +kernel
theorem part5 : test raw offers 5 1 = true := P f5
private theorem f6 : F mask raw 6 1 := by decide +kernel
theorem part6 : test raw offers 6 1 = true := P f6
private theorem f7 : F mask raw 7 1 := by decide +kernel
theorem part7 : test raw offers 7 1 = true := P f7
private theorem f8 : F mask raw 8 1 := by decide +kernel
theorem part8 : test raw offers 8 1 = true := P f8
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (M (M (M (f0) f1) f2) f4) f5) f6) f7) f8)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B4
