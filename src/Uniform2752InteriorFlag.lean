import Uniform2752InteriorPool

namespace Uniform2752.HM1Balance.PrefixFactor
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

def flagRow (c : Fin 6 → ℚ) (v : Fin 4 → ℚ) : ℚ × ℚ :=
  let new := c 3 * v 0 + c 4 * v 1 + c 5 * max (v 0) (v 1)
  (c 0 * v 0 + c 1 * v 1 + c 2 * max (v 0) (v 1) + new,
   c 0 * v 2 + c 1 * v 3 + c 2 * max (v 2) (v 3) + new)

def orderedChild (v : Fin 4 → ℚ) := v 0 ≤ v 1 ∧ v 2 ≤ v 3

theorem flag_linear (c : Fin 6 → ℚ) (v : Fin 4 → ℚ) (h : orderedChild v) :
    flagRow c v = ((c 0+c 3)*v 0 + (c 1+c 2+c 4+c 5)*v 1,
      c 0*v 2 + (c 1+c 2)*v 3 + c 3*v 0 + (c 4+c 5)*v 1) := by
  simp only [flagRow, max_eq_right h.1, max_eq_right h.2]
  apply Prod.ext <;> dsimp <;> ring

theorem flag_mono {c d : Fin 6 → ℚ} {v w : Fin 4 → ℚ}
    (hc : 0 ≤ c) (hv : 0 ≤ v) (hcd : c ≤ d) (hvw : v ≤ w) :
    flagRow c v ≤ flagRow d w := by
  have m (i : Fin 6) (j : Fin 4) : c i * v j ≤ d i * w j :=
    mul_le_mul (hcd i) (hvw j) (hv j) ((hc.trans hcd) i)
  have n (i : Fin 6) (j k : Fin 4) : c i * max (v j) (v k) ≤ d i * max (w j) (w k) :=
    mul_le_mul (hcd i) (max_le_max (hvw j) (hvw k))
      ((hv j).trans (le_max_left _ _)) ((hc.trans hcd) i)
  have extra := add_le_add (add_le_add (m 3 0) (m 4 1)) (n 5 0 1)
  exact ⟨add_le_add (add_le_add (add_le_add (m 0 0) (m 1 1)) (n 2 0 1)) extra,
    add_le_add (add_le_add (add_le_add (m 0 2) (m 1 3)) (n 2 2 3)) extra⟩

theorem flag_pool {ι : Type} (s : Finset ι) (c : Fin 6 → ℚ)
    (v : ι → Fin 4 → ℚ) (h : ∀ i ∈ s, orderedChild (v i)) :
    flagRow c (∑ i ∈ s, v i) = ∑ i ∈ s, flagRow c (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply Prod.ext <;> simp [flagRow]
  | @insert a s ha ih =>
    have h₁ := h a (mem_insert_self _ _)
    have h₂ : ∀ i ∈ s, orderedChild (v i) :=
      fun i hi => h i (mem_insert_of_mem hi)
    have hs : orderedChild (∑ i ∈ s, v i) := by
      simp only [orderedChild, sum_apply]
      exact ⟨sum_le_sum fun i hi => (h₂ i hi).1, sum_le_sum fun i hi => (h₂ i hi).2⟩
    have ht : orderedChild (v a + ∑ i ∈ s, v i) :=
      ⟨add_le_add h₁.1 hs.1, add_le_add h₁.2 hs.2⟩
    rw [sum_insert ha, sum_insert ha, ← ih h₂, flag_linear c _ ht,
      flag_linear c _ h₁, flag_linear c _ hs]
    apply Prod.ext <;> dsimp <;> ring

#print axioms flag_linear
#print axioms flag_mono
#print axioms flag_pool

end Uniform2752.HM1Balance.PrefixFactor
