import Uniform2754IncompleteTerminalMaskMarginal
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
namespace Terminal
open _root_.Uniform2754.IncompleteLaw (spec32 count32)
variable {s A : Finset (Fin n)} {H : Type} [Fintype H] [DecidableEq H]

theorem countPos : 0 < spec32.count := by rw [count32]; decide
theorem ranksPos : 0 < spec32.r := by decide

def maskPrice (A : Finset (Fin n)) (x : Fin n → Choice) :=
  ∑ j ∈ range spec32.count, comparisonPrice spec32 j A x

theorem maskPriceEq (sub : A ⊆ s) (x : Fin n → Choice) (sm : ∀ i ∈ A, (x i).2 < 16) :
    maskMean (fun m : MaskRow s => Masks.ind (aligned A x m)) = maskPrice A x :=
  sum_congr rfl fun j _ => marginal spec32 countPos ranksPos j sub x sm

theorem maskConst (s : Finset (Fin n)) :
    maskMean (fun _ : MaskRow s => (1:ℚ)) = 1 := by
  let x := fun _ : Fin n => (Run.dark,0)
  have e := maskPriceEq (s:=s) (A:=∅) (empty_subset _) x (by simp)
  simpa [aligned,Masks.ind,maskPrice,comparisonPrice,←NNRat.cast_sum,
    spec32.fee_mass countPos ranksPos] using e

theorem maskScale (F : MaskRow H → ℚ) (a : ℚ) :
    maskMean (fun m => F m * a) = maskMean F * a := by
  simp only [maskMean,sum_mul,mul_assoc]

theorem maskMono {F G : MaskRow H → ℚ} (h : ∀ m, F m ≤ G m) :
    maskMean F ≤ maskMean G := by
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro m _
  exact mul_le_mul_of_nonneg_left (h m) (prod_nonneg fun _ _ => by positivity)

theorem maskSeries {X : Type} (T : Finset X) (F : X → MaskRow H → ℚ) :
    maskMean (fun m => ∑ x ∈ T, F x m) = ∑ x ∈ T, maskMean (F x) := by
  unfold maskMean
  rw [sum_comm (s:=T)]
  apply sum_congr rfl
  intro j _
  rw [←mul_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]

#print axioms maskPriceEq
#print axioms maskConst
#print axioms maskSeries
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
