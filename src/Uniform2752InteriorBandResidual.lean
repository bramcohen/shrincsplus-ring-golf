import Uniform2752InteriorBandItems
import Uniform2752InteriorBandFeeSum

/-! Removing a submultiset conserves the full product, including
repeated indices. Grouping can only increase the residual cost. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
open Uniform2752InteriorBandTariff
open Uniform2752InteriorBandPrice (prodAt)
set_option autoImplicit false

theorem residual {ys js : List ℕ} (sub : js.Subperm ys) :
    ys.Perm (js ++ removeAll ys js) := by
  induction js generalizing ys with
  | nil => exact List.Perm.refl _
  | cons i js ih =>
    have h : i ∈ ys := sub.subset (by simp)
    have r := sub.erase i
    rw [List.erase_cons_head] at r
    exact (List.perm_cons_erase h).trans ((ih r).cons i)

theorem prod_perm (v : List ℕ) {a b : List ℕ} (p : a.Perm b) :
    prodAt v a = prodAt v b := by
  rw [Fees.prod_at,Fees.prod_at,(p.map _).prod_eq]

theorem factor (v : List ℕ) {xs L J : List ℕ} (p : L.Perm J)
    (sub : ∀ b, L.count b ≤ xs.count b) :
    prodAt v (xs.map code) = prodAt v (J.map code) *
      prodAt v (removeAll (xs.map code) (L.map code)) := by
  obtain ⟨l,h,g⟩ := List.subperm_iff.mp (List.subperm_iff_count.mpr sub)
  have r := residual (List.subperm_iff.mpr ⟨l.map code,h.map code,g.map code⟩)
  rw [prod_perm v r,← prod_perm v (p.map code)]
  simp only [Fees.prod_at,List.map_append,List.prod_append]

theorem raise (v x groups : List ℕ) (up : ∀ i, v.getD i 0 ≤ x.getD (groups.getD i 0) 0)
    (r : List ℕ) : prodAt v r ≤ prodAt x (r.map fun i => groups.getD i 0) := by
  simp only [Fees.prod_at]
  induction r with
  | nil => exact le_rfl
  | cons i r ih => simp only [List.map_cons,List.prod_cons]; exact Nat.mul_le_mul (up i) ih

#print axioms factor
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
