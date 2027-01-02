import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 18 8 4 WidthRun18B5.result
def mask : Nat := (eval% MaskColumns.widthMask "JdB@cOjQobNC^:ev:t~Yrw%o_F@qSF@9T:9|ERUKEQJ<y0*2on_!Fdfa49w<N+77Y5`Zz>eE(`g`cXTyp1HQA~ZdPxwLW##>#G4=EX~zmNBtQ+mWhb6Bp9lvjzs$buj)y4L$$EdwrGiuJgj{A%95j`ZnQC+UNw$WvNLS(B$p3433ra>h;TZ$xkaBDV<}>TQAnhiGNCJsymGUqh9RBGM$ZJhE{WXjwPLFcF<C?&8;XJEY5`^d7I8h$EFLw`%klzzDT=W@jjoXeqXJ4E{7g|ewO_>W}JZ+7A:mrhH")
def result := mkRes 18 mask raw
theorem ok : Ok 18 mask raw := ok_of 18 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B4
