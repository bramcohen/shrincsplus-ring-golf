import Uniform2754IncompleteD1Pascal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem flatRangeSum {α : Type} (n : ℕ) (g : ℕ → List α) (f : α → ℚ) :
    (((List.range n).flatMap g).map f).sum =
      ∑ i ∈ range n, ((g i).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.map_append,List.sum_append,ih,sum_range_succ]
    simp

theorem scaledMapSum {α : Type} (xs : List α) (f g : α → ℚ) (c : ℚ)
    (eq : ∀ x ∈ xs, f x = c * g x) :
    (xs.map f).sum = c * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,mul_add,
      eq x List.mem_cons_self,ih (fun y hy => eq y (List.mem_cons_of_mem _ hy))]

theorem factorShift {k d : ℕ} (h : d ≤ k) (c m : ℕ) (z : ℚ) :
    ((↑(c * m * 2^(k-d) : ℕ) : ℚ) * z) =
      (2:ℚ)^k * c * (m / (2:ℚ)^d * z) := by
  push_cast
  conv_rhs => rw [←Nat.sub_add_cancel h,pow_add]
  have nz : (2:ℚ)^d ≠ 0 := pow_ne_zero _ (by decide)
  calc
    _ = (2:ℚ)^(k-d) * c * (2^d * (m / (2:ℚ)^d)) * z := by
      rw [mul_div_cancel₀ _ nz]
      ac_rfl
    _ = _ := by ac_rfl

#print axioms flatRangeSum
#print axioms scaledMapSum
#print axioms factorShift
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
