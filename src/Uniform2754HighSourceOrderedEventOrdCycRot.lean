import Uniform2754HighSourceOrderedEventOrdCycGas
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Abel
/-!
Rotation of the cyclic run gas (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names.
Imports `OrdCycGas`; third piece of A4.

`cycOK` and `adjC` are written with `getB` (no wrap-around index arithmetic); here they are identified with the group
arithmetic of `Fin (m + 1)`:
* `cycOK_iff` : `cycOK U ↔ ∀ i, U i → U (i + 1) ∨ U (i - 1)`;  `adjC_eq` : `adjC U = ∑ i, [U i ∧ U (i + 1)]`.
* `rotA z a = fun i => a (i + z)`; `cycOK_rot`, `adjC_rot`, `wt_rot` : rotation invariance of the three ingredients.
* `Zcyc_rot` : `Zcyc B m (rotA z a) = Zcyc B m a`.
* `Zcyc_le_pow_of_zero` : if `a z = 0` for any `z`, `Zcyc B m a ≤ (1 + ρ) ^ pairPos m (Fin.tail (rotA z a))`
  (the hypotheses of `Zrun_le_pow` on `a`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
namespace Gas
open Finset
open scoped Classical
noncomputable section

theorem getB_fin {n : ℕ} (U : Fin n → Bool) (j : Fin n) : getB U j.val = U j := by
  unfold getB
  rw [dif_pos j.2]

theorem getB_zero {m : ℕ} (U : Fin (m + 1) → Bool) : getB U 0 = U 0 := by
  unfold getB
  rw [dif_pos (Nat.succ_pos m)]
  rfl

theorem succ_iff {m : ℕ} (U : Fin (m + 1) → Bool) (i : Fin (m + 1)) :
    U (i + 1) = true ↔ (getB U (i.val + 1) = true ∨ (i.val = m ∧ getB U 0 = true)) := by
  by_cases hi : i.val = m
  · have hl : i = Fin.last m := Fin.ext hi
    have h0 : getB U (m + 1) = false := by
      unfold getB
      rw [dif_neg (by omega)]
    rw [hl, Fin.last_add_one, Fin.val_last, h0, getB_zero]
    simp
  · have hlt : i.val < m := by
      have := i.2
      omega
    have hl : i < Fin.last m := by
      rw [Fin.lt_def, Fin.val_last]
      exact hlt
    have e : i + 1 = ⟨i.val + 1, by omega⟩ := Fin.ext (Fin.val_add_one_of_lt hl)
    have g : getB U (i.val + 1) = U ⟨i.val + 1, by omega⟩ := by
      unfold getB
      rw [dif_pos (by omega)]
    rw [e, g]
    simp [hi]

theorem pred_iff {m : ℕ} (U : Fin (m + 1) → Bool) (i : Fin (m + 1)) :
    U (i - 1) = true ↔ ((1 ≤ i.val ∧ getB U (i.val - 1) = true) ∨ (i.val = 0 ∧ getB U m = true)) := by
  by_cases hi : i.val = 0
  · have hz : i = 0 := Fin.ext (by simp [hi])
    have e : i - 1 = Fin.last m := Fin.ext (by rw [Fin.coe_sub_one, if_pos hz, Fin.val_last])
    have g : getB U m = U (Fin.last m) := by
      have := getB_fin U (Fin.last m)
      rwa [Fin.val_last] at this
    rw [e, ← g]
    simp [hi]
  · have h1 : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr hi
    have hz : ¬ i = 0 := fun h => hi (by simp [h])
    have e : i - 1 = ⟨i.val - 1, by have := i.2; omega⟩ :=
      Fin.ext (by rw [Fin.coe_sub_one, if_neg hz])
    have g : getB U (i.val - 1) = U ⟨i.val - 1, by have := i.2; omega⟩ := by
      unfold getB
      rw [dif_pos (by have := i.2; omega)]
    rw [e, g]
    simp [hi, h1]

theorem cycOK_iff {m : ℕ} (U : Fin (m + 1) → Bool) :
    cycOK U ↔ ∀ i : Fin (m + 1), U i = true → U (i + 1) = true ∨ U (i - 1) = true := by
  unfold cycOK
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  rw [succ_iff, pred_iff]
  tauto

theorem adjC_eq {m : ℕ} (U : Fin (m + 1) → Bool) :
    adjC U = ∑ i : Fin (m + 1), if U i = true ∧ U (i + 1) = true then 1 else 0 := by
  unfold adjC
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [succ_iff U i]

/-- Rotation of the activities. -/
def rotA {m : ℕ} (z : Fin (m + 1)) (a : Fin (m + 1) → ℚ) : Fin (m + 1) → ℚ := fun i => a (i + z)

theorem wt_rot {m : ℕ} (z : Fin (m + 1)) (a : Fin (m + 1) → ℚ) (U : Fin (m + 1) → Bool) :
    wt (m + 1) (rotA z a) (fun i => U (i + z)) = wt (m + 1) a U := by
  unfold wt rotA
  exact Fintype.prod_equiv (Equiv.addRight z) _ _ (fun i => rfl)

theorem cycOK_rot {m : ℕ} (z : Fin (m + 1)) (U : Fin (m + 1) → Bool) :
    cycOK (fun i => U (i + z)) ↔ cycOK U := by
  rw [cycOK_iff, cycOK_iff]
  constructor
  · intro h i hi
    have hj : U (i - z + z) = true := by
      rw [sub_add_cancel]
      exact hi
    have h2 := h (i - z) hj
    have e1 : i - z + 1 + z = i + 1 := by abel
    have e2 : i - z - 1 + z = i - 1 := by abel
    simp only [e1, e2] at h2
    exact h2
  · intro h i hi
    have h2 := h (i + z) hi
    have e1 : i + z + 1 = i + 1 + z := by abel
    have e2 : i + z - 1 = i - 1 + z := by abel
    rw [e1, e2] at h2
    exact h2

theorem adjC_rot {m : ℕ} (z : Fin (m + 1)) (U : Fin (m + 1) → Bool) :
    adjC (fun i => U (i + z)) = adjC U := by
  rw [adjC_eq, adjC_eq]
  refine Fintype.sum_equiv (Equiv.addRight z) _ _ (fun i => ?_)
  show (if U (i + z) = true ∧ U (i + 1 + z) = true then 1 else 0) =
    if U (i + z) = true ∧ U (i + z + 1) = true then 1 else 0
  rw [add_right_comm i 1 z]

theorem Zcyc_rot (B : ℚ) (m : ℕ) (a : Fin (m + 1) → ℚ) (z : Fin (m + 1)) :
    Zcyc B m (rotA z a) = Zcyc B m a := by
  unfold Zcyc
  refine Fintype.sum_equiv ((Equiv.addRight z).arrowCongr (Equiv.refl Bool)) _ _ (fun U' => ?_)
  have hU : U' = fun i => ((Equiv.addRight z).arrowCongr (Equiv.refl Bool) U') (i + z) := by
    funext i
    simp [Equiv.arrowCongr]
  generalize (Equiv.addRight z).arrowCongr (Equiv.refl Bool) U' = V at hU ⊢
  rw [hU]
  simp only [cycOK_rot, wt_rot, adjC_rot]

theorem Zcyc_le_pow_of_zero {B ρ α : ℚ} (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (m : ℕ) (a : Fin (m + 1) → ℚ) (z : Fin (m + 1)) (hz : a z = 0) (ha : ∀ i, 0 ≤ a i)
    (hα : ∀ i, a i ≤ α) (hc : ∀ i, a i * B * α + a i * B * ρ ≤ ρ * (1 + ρ)) :
    Zcyc B m a ≤ (1 + ρ) ^ pairPos m (Fin.tail (rotA z a)) := by
  rw [← Zcyc_rot B m a z]
  have h0 : rotA z a 0 = 0 := by
    show a (0 + z) = 0
    rw [zero_add]
    exact hz
  exact Zcyc_le_pow hB hρ hα0 hα1 m (rotA z a) h0 (fun i => ha _) (fun i => hα _) (fun i => hc _)

#print axioms cycOK_iff
#print axioms Zcyc_rot
#print axioms Zcyc_le_pow_of_zero
end
end Gas
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
