import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B8
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun15B9.result
def raw := trimStage Profile17B9.data 15 8 8 source
def mask : Nat := (eval% MaskColumns.widthMask "1k{Qy*;gYH9aLiH@*myVQW<(=%ehUL~3yP7suylbN:D|tmv?&MK#1wAcYoYLHHRyzT4<8{+$j9KY3*B5mI_4+iPcBa6!a;`47Y<pvsD<cJB1i~XK!vpzYLCy~x)%C8Nx1(3c(t3Q@K!f(Z`K%Q2wezj7JTWG{t8TZf5w`DQ~")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 15
def result := layer 15 raw offers enormous
theorem broadOK : wideTest 15 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 4 := by decide +kernel
theorem part2 : test raw offers 2 4 = true := P f2
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B8
