import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B9
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun22B10.result
def raw := trimStage Profile28B9.data 22 8 9 source
def mask : Nat := (eval% MaskColumns.widthMask "1rW{T1YMnW`2Iz@}Re7%LSH+!(OZj}gL`mJ|lT)48<ZxFuwXk:K<Ax#rTS!gDxJYjTFA&Fx4ub83uZ2vRt=y}ybB+B*2qxjDf8gRrsI;=xF;=jKG}|<ZT3C:k+%lXOoc<C5@GSbl}K(PR_>5)=x+MfFSsZ40l0Iu!A9$2q7g")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 22
def result := layer 22 raw offers enormous
theorem broadOK : wideTest 22 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 4 := by decide +kernel
theorem part2 : test raw offers 2 4 = true := P f2
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B9
