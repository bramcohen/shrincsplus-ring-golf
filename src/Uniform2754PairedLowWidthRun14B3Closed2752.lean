import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun14B4.result
def raw := trimStage Profile17B7.data 14 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "VBY_`L;oKbU(S<`=PNr9msemS%?59)+JG}hK!aiNhj@GqQL%e?Xir9F=Y4HSszMR!yk}pt<O48W@g9p2mLi+uA}6@IX`=OxJ*umck3Lt1I&iuGlMQzt|h2!v6MwJ&F36MSl:J`;9<u$L}:l(Iz:JI7z6TvSIx|id2ZOLvs4z2kkQ^RGh)w;sEL<F#|MyaSuOHAf03K{:*LVmHr_V%1Z%<1W8cQpYTr<CmdP@tvg~2714Y:2aq3A!ND`o(~?r9")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 14
def result := layer 14 raw offers enormous
theorem broadOK : wideTest 14 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 3 := by decide +kernel
theorem part2 : test raw offers 2 3 = true := P f2
private theorem f5 : F mask raw 5 4 := by decide +kernel
theorem part5 : test raw offers 5 4 = true := P f5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B3
