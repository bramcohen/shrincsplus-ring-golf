import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun14B4.result
def raw := trimStage Profile17B7.data 14 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "VBY_`L;oKbU(S<`=PNr9msemS%?59)+JG}hK!aiNhj@GqQL%e?Xir9F=Y4HSszMR!yk}pt<O48W@g9p2mLi+uA}6@IX`=OxJ*umck3Lt1I&iuGlMQzt|h2!v6MwJ&F36MSl:J`;9<u$L}:l(Iz:JI7z6TvSIx|id2ZOLvs4z2kkQ^RGh)w;sEL<F#|MyaSuOHAf03K{:*LVmHr_V%1Z%<1W8cQpYTr<CmdP@tvg~2714Y:2aq3A!ND`o(~?r9")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 14
def result := layer 14 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(14+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 14 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 3 = true := by decide +kernel
#print axioms fits2
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits2 fits5))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B3
