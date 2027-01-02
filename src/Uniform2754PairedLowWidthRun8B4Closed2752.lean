import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun8B5.result
def raw := trimStage Profile17B7.data 8 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "2}rpFWkS4SYBet&l*b|Uj$*nP&i6jOe<fJ%DgJ~)Nm(dftjj)}zmrmTX+xr-y{|`z{IQe_h5c2xS&DUE0)F#)F=M=pR`^!Rvx(CV6sX;;xGP?Dm1O!)jACh#M-P_?aWF~LW*KG?uAOgB}m)uUF<KWE;s&QKf!4x_%a1!Soi90IH7mqzJ+0}9HCv~<$%h@iC~Z<tvx#Xi-T}}XN9v1}4lpXEY?")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 8
def result := layer 8 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(8+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 8 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 3 = true := by decide +kernel
#print axioms fits0
theorem fits3 : MaskColumns.fitsSlice mask raw 3 6 = true := by decide +kernel
#print axioms fits3
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits3)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B4
