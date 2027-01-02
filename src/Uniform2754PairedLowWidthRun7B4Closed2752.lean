import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun7B5.result
def raw := trimStage Profile17B7.data 7 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "6m``)fqo0<w*B7w(m`rscz:{Zb?;EdX@l;sS%BwUU*hxyJ*}tb}1eJv:>RLiIDj1rKZR3tg(2&=FdOW``%zrLNjT}VK:1>ZL7wC5&$TE5E8:HEWk#dzUzHpub@)~eGbpkPIb0ADh@`LC^P%?mg~OBQVd({hK6;g1U2uI8g%`bmY=f%?BOmZmv}Z_O4Q4$Z4dkjOQT%43uxny|Fq97:E3om_YO^`Kf2!AvP%3HQLV?oX45ftZa5ijL4%t1L!9Dirt0H+gwqS=QkY9Kz}ps")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 7
def result := layer 7 raw offers enormous
theorem broadOK : wideTest 7 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 4 := by decide +kernel
theorem part0 : test raw offers 0 4 = true := P f0
private theorem f4 : F mask raw 4 5 := by decide +kernel
theorem part4 : test raw offers 4 5 = true := P f4
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f4)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B4
