import HeavySiteAcquire2752
import Uniform2752InteriorBandLateForest

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Purchase
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open BandSites
variable (L : Layout X) (t : Slot) (w : Root X) (P : X → ℚ)

open EndTree

theorem insert_cost (pos : ∀ x, 0 ≤ P x) (D : X) (U : Finset (Finset X)) :
    (∑ A ∈ insert {D} U, ∏ x ∈ A, P x) ≤ P D + ∑ A ∈ U, ∏ x ∈ A, P x := by
  by_cases mem : {D} ∈ U
  · rw [insert_eq_of_mem mem]
    exact le_add_of_nonneg_left (pos D)
  rw [sum_insert mem,prod_singleton]

theorem forest_buy (supp : Supported L t w) (pos : ∀ x, 0 ≤ P x)
    (one : ∀ x ∈ L.model.sitesOf t, w.a x = 1)
    (D O : X) (h b : ℕ) (k : Mark → X)
    (inj : ∀ U ∈ forest h b, Set.InjOn k U)
    (terms : ∀ U, w.coeff U ≠ 0 → w.coeff U ≤ 1 ∧
      (U = {D} ∨ U = {O} ∨ ∃ A ∈ forest h b, A.image k = U))
    (p : ℚ) (hp : 0 < p) (small : p ≤ 1)
    (cap : ∀ U ∈ forest h b, ∀ u ∈ U, P (k u) ≤ p)
    (cost : P D + P O + fee h p ≤ w.H) : Covered w P := by
  let F := (forest h b).image (fun A => A.image k)
  let T := insert {D} (insert {O} F)
  have paid : (∑ A ∈ T, ∏ x ∈ A, P x) ≤ w.H := by
    have base := relabel k P p hp small h b inj (fun U hu u e => ⟨pos _,cap U hu u e⟩) pos
    rw [add_assoc] at cost
    exact (insert_cost P pos D _).trans ((add_le_add le_rfl
      ((insert_cost P pos O _).trans (add_le_add le_rfl base))).trans cost)
  refine late L t w P supp pos one (le_trans ?_ paid)
  have eq : (∑ U ∈ T, ∏ x ∈ U, P x) =
      ∑ U : Finset X, if U ∈ T then ∏ x ∈ U, P x else 0 := by
    rw [sum_ite_mem,univ_inter]
  rw [eq]
  refine sum_le_sum fun U _ => ?_
  rw [if_pos (empty_subset U)]
  have nn : 0 ≤ ∏ x ∈ U, P x := prod_nonneg fun x _ => pos x
  by_cases nz : w.coeff U = 0
  · rw [nz,zero_mul]
    split <;> first | exact nn | exact le_rfl
  obtain ⟨le,mem⟩ := terms U nz
  have inside : U ∈ T := by simpa only [T,F,mem_insert,mem_image] using mem
  rw [if_pos inside]
  exact mul_le_of_le_one_left nn le
end Purchase

#print axioms Purchase.insert_cost
#print axioms Purchase.forest_buy
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
