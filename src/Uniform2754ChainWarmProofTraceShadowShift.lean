import Uniform2754ChainWarmProofTraceShadowMass

namespace WarmCore.Intake.Shadow
open Finset

theorem Lane.shift {B m z c w v : ℕ} (hv : v ≤ m) (h : Lane B (m-v) z c w) :
    Lane B m (B^v*z) c w := by
  obtain ⟨hc,r,hr,he⟩ := h
  refine ⟨hc,B^v*r,?_,?_⟩
  · have ht := Nat.mul_le_mul_left (B^v) hr
    rw [mul_left_comm (B^v) w, ← pow_add, Nat.add_sub_of_le hv, ← mul_assoc] at ht
    exact ht
  · have ht := congrArg (fun x => B^v*x) (show z % B^(m-v+1) = _ from he)
    rw [← Nat.mul_mod_mul_left, ← Nat.mul_mod_mul_left, ← pow_add,
        ← Nat.add_assoc, Nat.add_sub_of_le hv, mul_add, ← mul_assoc, ← pow_add,
        Nat.add_sub_of_le hv] at ht
    exact ht

/-- All checkpoint degrees through M can share one packed computation.
Terms above the requested digit vanish modulo its upper boundary. -/
theorem Lane.diagonal {B M m : ℕ} (hm : m ≤ M) (Z W : ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (scale : ℕ → ℕ) (hz : ∀ v ≤ m, Lane B (m-v) (Z v) (C v (m-v)) (W v))
    (cap : ∑ v ∈ range (M+1), scale v * W v < B) :
    (∑ v ∈ range (M+1), B^v * (scale v * Z v)) / B^m % B =
      ∑ v ∈ range (m+1), scale v * C v (m-v) := by
  let A (v : ℕ) := if v ≤ m then scale v * C v (m-v) else 0
  have eq : ∑ v ∈ range (m+1), scale v * C v (m-v) = ∑ v ∈ range (M+1), A v := by
    refine Eq.trans ?_ (sum_subset (range_mono (Nat.succ_le_succ hm)) ?_)
    · apply sum_congr rfl
      intro v hv
      exact (if_pos (Nat.le_of_lt_succ (mem_range.mp hv))).symm
    · intro v _ hv
      simp only [mem_range] at hv
      exact if_neg (by omega)
  rw [eq]
  apply Lane.read _ cap
  apply Lane.sum
  intro v _
  unfold A
  split
  · rename_i hv
    exact Lane.shift hv (Lane.scale _ (hz v hv))
  · rename_i hv
    refine ⟨Nat.zero_le _, 0, by simp, ?_⟩
    simp only [mul_zero, add_zero]
    exact Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (pow_dvd_pow B (show m+1 ≤ v by omega)) _)

#print axioms Lane.diagonal
end WarmCore.Intake.Shadow
