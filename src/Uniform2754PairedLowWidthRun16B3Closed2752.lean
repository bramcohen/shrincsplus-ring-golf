import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 16 8 3 WidthRun16B4.result
def mask : Nat := (eval% MaskColumns.widthMask "2tA+tB$xpdT%rBR)Z$GNn;h!cu&6ru>_J3Ny$tW9rbS{L1{*g%^;F$5;g;<gUfW=3AJ~0OXM6SZV!37dYB_=EGPw(u@L~9i_)~x(O:ZyP9N4^;zZYa?`;6D^qVl1zirB(wS7eFFUwSxTiH%t{4{%J~@RU7Gls=ajQMgjaM@(T>WIO*GBQ2pNo?jxs`Be*Ls}IrW7")
def result := mkRes 16 mask raw
theorem ok : Ok 16 mask raw := ok_of 16 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B3
