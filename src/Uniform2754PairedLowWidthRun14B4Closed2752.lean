import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 14 8 4 WidthRun14B5.result
def mask : Nat := (eval% MaskColumns.widthMask "e|QLpAiml#KPdn*&F}byD&~~o>D0G?MvSv3ZIiWa1_j=I?bvn>(F=(zT{O$gZ0;2zI?cEvN7;i*0Hdpj9{J!b1JXNWrxInw8e)@0n~xYQ^+&w{cS%gm@}R_9lmxmPWUWDGhg`=j`ut(7}0D&JVp|()vPUi7<YWV2JUJfKiZ+:`Mo&+l;I)cQ4G7l1I;$L_p)5@!M)#3WAG46E2Ws~V00q=&#}+EJkqB*fm&DvgcF!NuWDy0UmWs1<rZqieYUrIP9L(K&(jDw)Oe^gi%{~m?4%#rlhz#HFT4~qvtfFa@1}=rx7{ysq@{VXkrT4NA{xbv)LP*0Rn%ONQ#mbBW!UcjtpY}TkX<")
def result := mkRes 14 mask raw
theorem ok : Ok 14 mask raw := ok_of 14 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B4
