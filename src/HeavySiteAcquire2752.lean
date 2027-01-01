import HeavySiteTable2752
import Uniform2752InteriorBandPricedSel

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

def Supported := ∀ U, w.coeff U ≠ 0 → U ⊆ L.model.sitesOf t

def Covered := ∀ J, acquire w.coeff P J ≤ w.H * ∏ x ∈ J, w.a x

theorem restrict (supp : Supported L t w)
    (ok : ∀ J ⊆ L.model.sitesOf t, acquire w.coeff P J ≤ w.H * ∏ x ∈ J, w.a x) :
    Covered w P := by
  intro J
  by_cases sub : J ⊆ L.model.sitesOf t
  · exact ok J sub
  have eq : acquire w.coeff P J = 0 := by
    refine sum_eq_zero fun U _ => ?_
    split
    · rename_i h
      have zero : w.coeff U = 0 := by
        by_contra nz
        exact sub (h.trans (supp U nz))
      rw [zero,zero_mul]
    rfl
  rw [eq]
  exact mul_nonneg w.hh (prod_nonneg fun x _ => w.ha x)

def Dominates := ∀ U, w.coeff U ≠ 0 → U ∈ L.model.Mon t ∧ w.coeff U ≤ L.coeff t U

theorem physical (dom : Dominates L t w)
    (onSite : ∀ x ∈ L.model.sitesOf t, L.donor x ≤ w.a x)
    (pos : ∀ x, 0 ≤ P x)
    (pay : ∀ J : Finset X,
      ∑ U ∈ (L.model.Mon t).filter (fun U => J ⊆ U), L.coeff t U * ∏ x ∈ U, P x ≤
        w.H * ∏ x ∈ J, L.donor x) : Covered w P := by
  refine restrict L t w P ?_ ?_
  · intro U nz x hx
    exact mem_filter.mpr ⟨mem_univ _,L.owner (dom U nz).1 hx⟩
  intro J sub
  refine le_trans ?_ ((pay J).trans (mul_le_mul_of_nonneg_left
    (prod_le_prod (fun x _ => L.donor0 x) (fun x hx => onSite x (sub hx))) w.hh))
  unfold acquire
  have eq (g : Finset X → ℚ) :
      (∑ U ∈ L.model.Mon t, g U) = ∑ U : Finset X, if U ∈ L.model.Mon t then g U else 0 := by
    rw [sum_ite_mem,univ_inter]
  rw [sum_filter,eq]
  refine sum_le_sum fun U _ => ?_
  by_cases nz : w.coeff U = 0
  · have h : 0 ≤ L.coeff t U * ∏ x ∈ U, P x := mul_nonneg (L.coeff0 t U) (prod_nonneg fun x _ => pos x)
    simp only [nz,zero_mul,ite_self]
    split_ifs <;> first | exact h | exact le_rfl
  rw [if_pos (dom U nz).1]
  split
  · exact mul_le_mul_of_nonneg_right (dom U nz).2 (prod_nonneg fun x _ => pos x)
  exact le_rfl

theorem late (supp : Supported L t w) (pos : ∀ x, 0 ≤ P x)
    (one : ∀ x ∈ L.model.sitesOf t, w.a x = 1)
    (plain : acquire w.coeff P ∅ ≤ w.H) : Covered w P := by
  refine restrict L t w P supp fun J sub => ?_
  rw [prod_eq_one (fun x hx => one x (sub hx)),mul_one]
  refine le_trans ?_ plain
  unfold acquire
  refine sum_le_sum fun U _ => ?_
  rw [if_pos (empty_subset U)]
  split
  · exact le_rfl
  exact mul_nonneg (w.hc U) (prod_nonneg fun x _ => pos x)
end Purchase

#print axioms Purchase.restrict
#print axioms Purchase.physical
#print axioms Purchase.late
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
