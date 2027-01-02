import ShrinkWidthRows2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun26B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun26B8.result
def raw := trimStage Profile28B7.data 26 9 7 source
def mask : Nat := (eval% MaskColumns.widthMask "kA;k4qbl(1$3Kf~cQDKj+-f+&^}~clsB8;B#*%;LgvmNuYwK(Rd@PBlHuR{1I5nMuE@DR>*21f6zJx}_5x)1b`GF^7IJ9_rFSmgU$TI~b}n*;3xRArFxe5=axq0(IPK@IWLI!tujSJSZfWa{q~l{eR*%yX0cTOY%cQh}y@joSrrjYU7bL2;66{Z3drB)^@Cf&tZ~e%1s5~vftRi?E1hSv}lWFeQ3}T")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 26
def result := layer 26 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(26+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 26 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B7
