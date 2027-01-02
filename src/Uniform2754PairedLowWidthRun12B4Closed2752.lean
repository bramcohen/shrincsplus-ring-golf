import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 12 8 4 WidthRun12B5.result
def mask : Nat := (eval% MaskColumns.widthMask "n`b(Uc1PPaS^t!eA2uK;nEZ}tljiiUO2cXuyG3@D#Y?+?ivQ~&M;Q+;r{coe*hj%P!$0#>*BfTU<8<?YDH:xaT*(>Pi4xNZNY^&ayH|raZK;YMNuG9}v!exHF!dW#btN=wFDZ|A2~uYz4<sq:p&F:r7ax72$wUaIjN=_T&Ea4Bp738!J&4bz!2MLetL{xwKk}JEUTgXP:=xmPrb)&Nwo5IXo4mBFbrP~WOlld3v@BsDsJk=u^wkuJL`UCh0tL~X5S#q`v)l>e8mhdv3~Pt_xDuS6>GM$dY?0t!1DdDS")
def result := mkRes 12 mask raw
theorem ok : Ok 12 mask raw := ok_of 12 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B4
