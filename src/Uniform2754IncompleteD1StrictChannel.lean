import Uniform2754IncompleteD1ThinStrictDot

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide.Thinning

theorem partialSum {α : Type} (A : Finset α) (k : ℕ) (w : α → ℕ) (f : α → ℕ → ℚ) :
    partialBinomial k (fun j => ∑ a ∈ A, (w a : ℚ) * f a j) =
      ∑ a ∈ A, (w a : ℚ) * partialBinomial k (f a) := by
  simp only [partialBinomial,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem partialChannel {α : Type} (A : Finset α) (q : ℕ) (m : ℕ → ℕ)
    (w : α → ℕ → ℕ) (f : α → ℕ → ℚ) :
    ∑ k ∈ range (q+1), (m k : ℚ) * partialBinomial k
      (fun j => ∑ a ∈ A, (w a k : ℚ) * f a j) =
      ∑ a ∈ A, ∑ j ∈ range (q+1),
        (strictThin q (fun k => m k * w a k) j : ℚ) * f a j := by
  simp only [partialSum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [←strictDot]
  simp only [Nat.cast_mul,mul_assoc]

theorem partialAt (k : ℕ) {f g : ℕ → ℚ} (h : ∀ j < k, f j = g j) :
    partialBinomial k f = partialBinomial k g := by
  exact sum_congr rfl fun j hj => congrArg ((k.choose j:ℚ) * ·) (h j (mem_range.mp hj))

#print axioms partialChannel
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
