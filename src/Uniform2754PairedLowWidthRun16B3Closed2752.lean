import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun16B4.result
def raw := trimStage Profile17B7.data 16 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "2tA+tB$xpdT%rBR)Z$GNn;h!cu&6ru>_J3Ny$tW9rbS{L1{*g%^;F$5;g;<gUfW=3AJ~0OXM6SZV!37dYB_=EGPw(u@L~9i_)~x(O:ZyP9N4^;zZYa?`;6D^qVl1zirB(wS7eFFUwSxTiH%t{4{%J~@RU7Gls=ajQMgjaM@(T>WIO*GBQ2pNo?jxs`Be*Ls}IrW7")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem broadOK : wideTest 16 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 3 := by decide +kernel
theorem part2 : test raw offers 2 3 = true := P f2
private theorem f5 : F mask raw 5 4 := by decide +kernel
theorem part5 : test raw offers 5 4 = true := P f5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B3
