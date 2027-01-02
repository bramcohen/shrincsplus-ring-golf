import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun27B6.result
def raw := trimStage Profile28B7.data 27 9 5 source
def mask : Nat := (eval% MaskColumns.widthMask "AHfeB0tLWlMI%l&iT0Ih#3BUv`LHn+wJ`|ISS^1BSP5Y6hAaFNezp|r#e3Pz{FIV6Akr3`MxBrMTIvOqbQ`&6V$9t#c3Ue;+=v8*f$K75-G<57Fvk}=@726qlGR#gm~wf5fbWZqDNBr|auHk5v8Hf#kRLt}FE?fzwAQOm&8w1|?WC6aJbVkcTtxI!m&yyQ7&>hV2ZdS(5(~qL)FhyPz)1n~+kc`K2<C9RofQ>JQySRUxILtX2cV7!8V@zy&(6*;EgFTkiPwj@(>NsRHHDPI<e{sQ{DA1ASCMt~&JzQPtXzOXFtF)U!2T")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 27
def result := layer 27 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(27+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 27 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true := by decide +kernel
#print axioms fits1
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 1 = true := by decide +kernel
#print axioms fits4
theorem fits5 : MaskColumns.fitsSlice mask raw 5 1 = true := by decide +kernel
#print axioms fits5
theorem fits6 : MaskColumns.fitsSlice mask raw 6 1 = true := by decide +kernel
#print axioms fits6
theorem fits7 : MaskColumns.fitsSlice mask raw 7 2 = true := by decide +kernel
#print axioms fits7
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits4 (MaskColumns.appendFits fits5 (MaskColumns.appendFits fits6 fits7))))))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B5
