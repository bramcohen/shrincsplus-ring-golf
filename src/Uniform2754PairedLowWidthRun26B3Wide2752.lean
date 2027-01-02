import ShrinkWidthRows2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun26B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun26B4.result
def raw := trimStage Profile28B7.data 26 9 3 source
def mask : Nat := (eval% MaskColumns.widthMask "1^p622%#bYn_Tn+:q=yVTCR?}#:^UTFaDOts<yY3)MXNqFs!w$v6;t&1(q)*dzR320#bn1BvAE@U8i~O@%xjW_T|>whk6+0w:FAz2lc7E`XV3cHeff?V!LwR+)v3^}VLEb}?E(7MQk?:?L$EVh)piV65B=X`uPH0poPbK=}nhl&zKnv:aglhXJ")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 26
def result := layer 26 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(26+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 26 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B3
