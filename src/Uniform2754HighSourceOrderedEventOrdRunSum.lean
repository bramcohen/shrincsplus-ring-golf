import Uniform2754HighSourceOrderedEventOrdPathGas
/-!
The run gas as a configuration sum (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names.  Imports `OrdPathGas`
(clyde-highdeep); first piece of A4.

`Zrun` of `OrdPathGas` is defined by the three-state recursion `runStep`.  Here it is identified with its meaning:
* `okR n U c sat` : the run condition on the chosen set `U` of the positions `0 .. n-1`, with a virtual position before `0`
  that is chosen (`c`) and already has a chosen neighbour (`sat`): every chosen position has a chosen neighbour, a pending
  previous position (`c` without `sat`) is satisfied by `U 0`.
* `runFrom_eq_rsum` : the recursion from any state `(u, p, s)` is the configuration sum with the three boundary cases.
* `Zrun_eq_sum` : `Zrun B n a = ∑_U wt U * B ^ adj U` over the `U` in which every chosen position has a chosen neighbour.
* `Zsum_le_pow` : that configuration sum is at most `(1 + ρ) ^ pairPos n a` (`Zrun_le_pow`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
namespace Gas
open Finset
open scoped Classical
noncomputable section

/-- The run condition with a boundary state: `c` = the position before `0` is chosen, `sat` = it has a chosen neighbour. -/
def okR : (n : ℕ) → (Fin n → Bool) → Bool → Bool → Prop
  | 0, _, c, sat => c = true → sat = true
  | n + 1, U, c, sat =>
      if U 0 = true then okR n (Fin.tail U) true (c || hd n (Fin.tail U))
      else okR n (Fin.tail U) false false ∧ (c = true → sat = true)

theorem okR_cons_true (n : ℕ) (V : Fin n → Bool) (c sat : Bool) :
    okR (n + 1) (Fin.cons true V) c sat ↔ okR n V true (c || hd n V) := by
  simp [okR, Fin.cons_zero, Fin.tail_cons]

theorem okR_cons_false (n : ℕ) (V : Fin n → Bool) (c sat : Bool) :
    okR (n + 1) (Fin.cons false V) c sat ↔ okR n V false false ∧ (c = true → sat = true) := by
  simp [okR, Fin.cons_zero, Fin.tail_cons]

theorem okR_hd {n : ℕ} (V : Fin n → Bool) (c sat sat' : Bool) (h : hd n V = true) :
    okR n V c sat ↔ okR n V c sat' := by
  cases n with
  | zero => exact absurd h (by simp [hd])
  | succ n =>
    have h0 : V 0 = true := h
    simp [okR, h0]

/-- The configuration sum with the three boundary cases. -/
def rsum (B : ℚ) (n : ℕ) (a : Fin n → ℚ) (w : ℚ × ℚ × ℚ) : ℚ :=
  ∑ U : Fin n → Bool, wt n a U * B ^ adj n U *
    (w.1 * (if okR n U false false then 1 else 0) +
      (if hd n U = true then B else 1) *
        (w.2.1 * (if okR n U true false then 1 else 0) + w.2.2 * (if okR n U true true then 1 else 0)))

theorem runFrom_eq_rsum (B : ℚ) :
    ∀ (n : ℕ) (a : Fin n → ℚ) (w : ℚ × ℚ × ℚ),
      (runFrom B n a w).1 + (runFrom B n a w).2.2 = rsum B n a w := by
  intro n
  induction n with
  | zero =>
    intro a w
    show w.1 + w.2.2 = rsum B 0 a w
    unfold rsum
    rw [Fintype.sum_unique]
    simp [wt, adj, hd, okR]
  | succ n ih =>
    intro a w
    show (runFrom B n (Fin.tail a) (runStep B (a 0) w)).1 +
        (runFrom B n (Fin.tail a) (runStep B (a 0) w)).2.2 = rsum B (n + 1) a w
    rw [ih]
    unfold rsum
    rw [sum_cons_bool]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [wt_cons, wt_cons, adj_cons, adj_cons, hd_cons, hd_cons]
    simp only [okR_cons_true, okR_cons_false, runStep]
    by_cases hh : hd n V = true
    · have e1 : okR n V true true ↔ okR n V true false := okR_hd V true true false hh
      simp [hh, e1, pow_add]
      split_ifs <;> ring
    · have hh' : hd n V = false := by simpa using hh
      simp [hh']
      split_ifs <;> ring

/-- `Zrun` is the configuration sum over the chosen sets in which every chosen position has a chosen neighbour. -/
theorem Zrun_eq_sum (B : ℚ) (n : ℕ) (a : Fin n → ℚ) :
    Zrun B n a =
      ∑ V : Fin n → Bool, wt n a V * B ^ adj n V * (if okR n V false false then 1 else 0) := by
  unfold Zrun
  rw [runFrom_eq_rsum]
  unfold rsum
  refine Finset.sum_congr rfl fun V _ => ?_
  simp

/-- The configuration sum is at most `(1 + ρ) ^ pairPos n a` under the hypotheses of `Zrun_le_pow`. -/
theorem Zsum_le_pow {B ρ α : ℚ} (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ)
    (a : Fin n → ℚ) (ha : ∀ i, 0 ≤ a i) (hα : ∀ i, a i ≤ α)
    (hc : ∀ i, a i * B * α + a i * B * ρ ≤ ρ * (1 + ρ)) :
    ∑ V : Fin n → Bool, wt n a V * B ^ adj n V * (if okR n V false false then 1 else 0) ≤
      (1 + ρ) ^ pairPos n a := by
  rw [← Zrun_eq_sum]
  exact Zrun_le_pow hB hρ hα0 hα1 n a ha hα hc

#print axioms runFrom_eq_rsum
#print axioms Zrun_eq_sum
#print axioms Zsum_le_pow
end
end Gas
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
