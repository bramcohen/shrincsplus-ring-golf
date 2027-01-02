import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B10
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 20)
def raw := trimStage Profile28B9.data 20 8 10 source
def mask : Nat := (eval% MaskColumns.widthMask "1k{QWQ`=M|TLy{&g;6XDMS6rK9ZmOm2CvRnD!(jpr:@NKopreZjC7=O;nUdrn^igVEgF<m!aYvEh8OJ6PFq5zLF5Ph4<}_2hv~FW~mQ3IkWvYHjf$tk{jlk;56IhsrYt<5YN?YYsc^T&24b^7kwj=<I9l&*dc!Y;Ry2^1F&2")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 20
def result := layer 20 raw offers enormous
theorem broadOK : wideTest 20 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 4 := by decide +kernel
theorem part0 : test raw offers 0 4 = true := P f0
private theorem f4 : F mask raw 4 5 := by decide +kernel
theorem part4 : test raw offers 4 5 = true := P f4
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f4)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B10
