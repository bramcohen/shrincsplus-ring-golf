import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun18B5.result
def raw := trimStage Profile28B7.data 18 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "JdB@cOjQobNC^:ev:t~Yrw%o_F@qSF@9T:9|ERUKEQJ<y0*2on_!Fdfa49w<N+77Y5`Zz>eE(`g`cXTyp1HQA~ZdPxwLW##>#G4=EX~zmNBtQ+mWhb6Bp9lvjzs$buj)y4L$$EdwrGiuJgj{A%95j`ZnQC+UNw$WvNLS(B$p3433ra>h;TZ$xkaBDV<}>TQAnhiGNCJsymGUqh9RBGM$ZJhE{WXjwPLFcF<C?&8;XJEY5`^d7I8h$EFLw`%klzzDT=W@jjoXeqXJ4E{7g|ewO_>W}JZ+7A:mrhH")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 18
def result := layer 18 raw offers enormous
theorem broadOK : wideTest 18 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 1 := by decide +kernel
theorem part1 : test raw offers 1 1 = true := P f1
private theorem f2 : F mask raw 2 2 := by decide +kernel
theorem part2 : test raw offers 2 2 = true := P f2
private theorem f4 : F mask raw 4 2 := by decide +kernel
theorem part4 : test raw offers 4 2 = true := P f4
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (f0) f1) f2) f4) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B4
