import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B10
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 27)
def raw := trimStage Profile28B9.data 27 9 10 source
def mask : Nat := (eval% MaskColumns.widthMask "cIvLJ!+M$x{f!aL~ovMhdbo1^&TuUNuwR+RmqAu``x0W#cDlqBL!W5EX_*VE{BvW}:||UdwYw|1G2;%dJovdAkcgaVc|~qbA*8V6yso~#(c;hg)@E*T4xsV2ajAmEb*m:)Sn#Z)kQovyb}gvN:xMx:!A4y!Z%7w835HWoh+PR~uv_{pO9ZoRLP(E:Q<Wcpv@F=!BHqYQX")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 27
def result := layer 27 raw offers enormous
theorem broadOK : wideTest 27 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 4 := by decide +kernel
theorem part2 : test raw offers 2 4 = true := P f2
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B10
