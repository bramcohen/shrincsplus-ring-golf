import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 7 8 4 WidthRun7B5.result
def mask : Nat := (eval% MaskColumns.widthMask "6m``)fqo0<w*B7w(m`rscz:{Zb?;EdX@l;sS%BwUU*hxyJ*}tb}1eJv:>RLiIDj1rKZR3tg(2&=FdOW``%zrLNjT}VK:1>ZL7wC5&$TE5E8:HEWk#dzUzHpub@)~eGbpkPIb0ADh@`LC^P%?mg~OBQVd({hK6;g1U2uI8g%`bmY=f%?BOmZmv}Z_O4Q4$Z4dkjOQT%43uxny|Fq97:E3om_YO^`Kf2!AvP%3HQLV?oX45ftZa5ijL4%t1L!9Dirt0H+gwqS=QkY9Kz}ps")
def result := mkRes 7 mask raw
theorem ok : Ok 7 mask raw := ok_of 7 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B4
