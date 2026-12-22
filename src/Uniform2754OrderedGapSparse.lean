import Uniform2754OrderedGapForwardBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}



theorem sparse_bound {α : Type} [DecidableEq α] (T S : Finset α) (hS : S ⊆ T)
    (v pay : α → ℕ) (f : α → ℚ) (D : ℚ)
    (hf : ∀ a ∈ T, 0 ≤ f a ∧ (v a ≠ 0 → f a ≤ D))
    (hp : ∀ a ∈ S, v a ≤ pay a * 2^129) :
    (∑ a ∈ T, Directed.bill (v a) * f a) ≤
      (∑ a ∈ S, Directed.state (pay a) * f a) +
      Directed.bill ((∑ a ∈ T, v a) - ∑ a ∈ S, v a) * D := by
  have sub : (∑ a ∈ T, v a) - ∑ a ∈ S, v a = ∑ a ∈ T \ S, v a := by
    exact Nat.sub_eq_of_eq_add (sum_sdiff hS).symm
  have sum : Directed.bill (∑ a ∈ T \ S, v a) = ∑ a ∈ T \ S, Directed.bill (v a) := by
    simp only [Directed.bill,Nat.cast_sum,sum_div]
  rw [sub,sum,sum_mul,←sum_sdiff hS,add_comm]
  apply add_le_add
  · refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_right
      (Directed.state_bound (hp a ha)) (hf a (hS ha)).1
  refine sum_le_sum fun a ha => ?_
  by_cases e : v a = 0
  · simp [e,Directed.bill]
  exact mul_le_mul_of_nonneg_left ((hf a (mem_sdiff.mp ha).1).2 e)
    (by unfold Directed.bill;positivity)

theorem rounded_bound (x : ℕ) : x ≤ Book.rounded x (2^129) * 2^129 := by
  change x ≤ (x+2^129-1)/2^129 * 2^129
  rw [mul_comm]
  have := Nat.mod_add_div (x+2^129-1) (2^129)
  have := Nat.mod_lt (x+2^129-1) (by decide : 0 < 2^129)
  omega

#print axioms sparse_bound

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
