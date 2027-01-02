import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B6
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun22B7.result
def raw := trimStage Profile28B7.data 22 8 6 source
def mask : Nat := (eval% MaskColumns.widthMask "6}4W8#Vj`?{!ZW6K=RtHd@!kttZORA:`UtVQ3HtuX1Kx=6Ma6hs{3OE60x4v%rPIlu4|m|vc*{2:*sT(w>_mMtX(vNdL|~IUFZaj8+hQ4nv<^S#TPF_a@yl{a!gi_skNr%!*Jz~(}Q_V42_r2qR72ZiV`gfybu;K:?cj^::g^x$Yotfz;BG=ki2NXKCxR~M21juU^YJol~bsi+lb3aC}Zo")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 22
def result := layer 22 raw offers enormous
theorem broadOK : wideTest 22 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 1 := by decide +kernel
theorem part1 : test raw offers 1 1 = true := P f1
private theorem f2 : F mask raw 2 2 := by decide +kernel
theorem part2 : test raw offers 2 2 = true := P f2
private theorem f4 : F mask raw 4 2 := by decide +kernel
theorem part4 : test raw offers 4 2 = true := P f4
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (f0) f1) f2) f4) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B6
