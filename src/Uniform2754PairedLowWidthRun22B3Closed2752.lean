import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun22B4.result
def raw := trimStage Profile28B7.data 22 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "3;g;D5pXWv#R8T}vV*$Eczi%~|i9@k|AdRQpSGZw^&+ABi|$q>+QRZ4<*b}!0hoNYRTvjx{)|wXkahrjf3aXvp%|Od019<yYCm?*JxJrU}}F<k(S7U3QWxqBaGCF8NAA:j)Jd_2p!3R<yelu9c=2KbWFxe_yG!^g3LhmwB~i}1k$~quoHGo70H2v*eZrr")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 22
def result := layer 22 raw offers enormous
theorem broadOK : wideTest 22 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 2 := by decide +kernel
theorem part2 : test raw offers 2 2 = true := P f2
private theorem f4 : F mask raw 4 2 := by decide +kernel
theorem part4 : test raw offers 4 2 = true := P f4
private theorem f6 : F mask raw 6 2 := by decide +kernel
theorem part6 : test raw offers 6 2 = true := P f6
private theorem f8 : F mask raw 8 1 := by decide +kernel
theorem part8 : test raw offers 8 1 = true := P f8
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (f0) f2) f4) f6) f8)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B3
