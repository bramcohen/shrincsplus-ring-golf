import Uniform2752InteriorQuotas

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

theorem prefix_sum {ι : Type} (s : Finset ι) (sz : ℕ → ℕ) (depth d : ℕ)
    (hd : 0 < d) (M : ∀ b, Fin (sz b) → Fin (sz (b+1)) → ℕ)
    (X : ι → ∀ b, Fin (sz b) → ℚ)
    (A : ι → ∀ b, Fin (sz b) → ℕ)
    (V : ∀ b, Fin (sz b) → ℕ)
    (top : ∀ c ∈ s, ∀ i, X c depth i ≤ A c depth i)
    (step : ∀ c ∈ s, ∀ b < depth, ∀ i, (d : ℚ) * X c b i ≤
      (d : ℚ) * A c b i + ∑ j, (M b i j : ℚ) * X c (b+1) j)
    (last : ∀ i, ∑ c ∈ s, A c depth i ≤ V depth i)
    (row : ∀ b < depth, ∀ i,
      d * (∑ c ∈ s, A c b i) + ∑ j, M b i j * V (b+1) j ≤ d * V b i) :
    ∀ i, ∑ c ∈ s, X c 0 i ≤ (V 0 i : ℚ) := by
  have pos : (0 : ℚ) < d := by exact_mod_cast hd
  have bound (b : ℕ) (hb : b ≤ depth) :
      ∀ i, ∑ c ∈ s, X c b i ≤ (V b i : ℚ) := by
    induction hb using Nat.decreasingInduction with
    | self =>
      intro i
      have hi := (Nat.cast_le (α := ℚ)).mpr (last i)
      rw [Nat.cast_sum] at hi
      exact (sum_le_sum fun c hc => top c hc i).trans hi
    | of_succ b h ih =>
      intro i
      have hi := (Nat.cast_le (α := ℚ)).mpr (row b h i)
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] at hi
      apply le_of_mul_le_mul_left _ pos
      rw [Finset.mul_sum]
      refine (sum_le_sum fun c hc => step c hc b h i).trans ?_
      rw [sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
      refine le_trans (add_le_add le_rfl ?_) hi
      refine sum_le_sum fun j _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (ih j) (Nat.cast_nonneg _)
  exact bound 0 (Nat.zero_le _)

theorem prefix_members (k : Fin 3) (q : ℕ) (S : Source k q)
    (s : Finset Case) (m : ℕ) (init V : Fin m → ℕ)
    (X : Case → Fin m → ℚ) (n : ℕ)
    (pay : ∀ c ∈ s,
      avg (fun a => avg (S.family.toPaths.sched selected c a)) ≤
        handoff * ((∑ i, (init i : ℚ) * X c i) / denom k q))
    (bound : ∀ i, ∑ c ∈ s, X c i ≤ (V i : ℚ))
    (cap : ∑ i, init i * V i ≤ n) :
    (∑ c ∈ s, ∑ x ∈ S.family.toPaths.members selected c,
      avg (fun a => avg (S.family.toPaths.mass x a))) ≤
      handoff * ((n : ℚ) / denom k q) := by
  have hcap := (Nat.cast_le (α := ℚ)).mpr cap
  simp only [Nat.cast_sum, Nat.cast_mul] at hcap
  have h : (∑ c ∈ s, ∑ x ∈ S.family.toPaths.members selected c,
      avg (fun a => avg (S.family.toPaths.mass x a))) ≤
      ∑ c ∈ s, handoff * ((∑ i, (init i : ℚ) * X c i) / denom k q) := by
    refine sum_le_sum fun c hc => ?_
    rw [← S.family.toPaths.average selected c]
    exact pay c hc
  refine h.trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (le_trans ?_ hcap) (by unfold denom; positivity))
    (by norm_num [handoff])
  refine sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (bound i) (Nat.cast_nonneg _)

#print axioms prefix_sum
#print axioms prefix_members
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
