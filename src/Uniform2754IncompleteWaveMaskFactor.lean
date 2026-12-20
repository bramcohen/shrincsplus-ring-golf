import Uniform2754IncompleteWaveProjection
import Uniform2754IncompleteTerminalMaskPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
open _root_.Uniform2754.IncompleteLaw (spec28 spec32)
variable {s A : Finset (Fin n)}

def midPrice (A : Finset (Fin n)) (x : Fin n → Choice) :=
  ∑ j ∈ range spec28.count, comparisonPrice spec28 j A x

theorem midPriceEq (sub : A ⊆ s) (x : Fin n → Choice) (sm : ∀ i ∈ A, (x i).2 < 16) :
    midMean (fun m : MaskRow s => Masks.ind (aligned A x m)) = midPrice A x :=
  sum_congr rfl fun j _ => Terminal.marginal spec28 (by decide) (by decide) j sub x sm

theorem midConst (s : Finset (Fin n)) :
    midMean (fun _ : MaskRow s => (1:ℚ)) = 1 := by
  let x := fun _ : Fin n => (Run.dark,0)
  have e := midPriceEq (s:=s) (A:=∅) (empty_subset _) x (by simp)
  simpa [aligned,Masks.ind,midPrice,comparisonPrice,←NNRat.cast_sum,
    spec28.fee_mass (by decide) (by decide)] using e

theorem midScale (F : MaskRow s → ℚ) (a : ℚ) :
    midMean (fun m => F m * a) = midMean F * a := by
  simp only [midMean,sum_mul,mul_assoc]

theorem maskLeft (a : ℚ) (F : MaskRow s → ℚ) :
    maskMean (fun m => a * F m) = a * maskMean F := by
  simp only [mul_comm a,maskScale]

theorem maskFactor (mid : Matches spec28 midCode) (last : Matches spec32 lastCode)
    (s : Finset (Fin n)) (a b c d : MaskRow s → ℚ) (g : EndRow s → ℚ) :
    avg (fun v => a (compare7 s v) * (b (compare8 s v) *
      (c (compare9 s v) * (d (compare10 s v) * g (guardColumn s v))))) =
    midMean a * (maskMean b * (maskMean c * (maskMean d * avg g))) := by
  rw [fourLaw mid last s (fun i j m l z => a i * (b j * (c m * (d l * g z))))]
  simp only [avgTimes,maskLeft,maskScale,midScale]

#print axioms midPriceEq
#print axioms midConst
#print axioms maskFactor
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
