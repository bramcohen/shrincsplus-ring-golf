import Uniform2752InteriorBandTargetSite
import Uniform2752InteriorBandSmallColumn
import Uniform2752InteriorBandAgeSum

/-! Use each actual first site in the two interior column sums.
Coordinates outside the open interval are suppressed. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BandSites
set_option autoImplicit false


open Finset
open scoped Classical
noncomputable section

namespace Target
variable (w : Target) (j : Slot) (early : j.val ≤ 27) (b : Site)

def first (i : Fin 9) (x : ℕ) : Site :=
  w.site (.first j i) x (by have h := early; rw [Role.date]; omega)

def charge (i : Fin 9) (x : ℕ) (c : ℚ) : ℚ :=
  if 0 < x ∧ x < 2^i.val then excess (w.first j early i x) b * c else 0

def intensity (c : ℚ) := rho (b.role.date-j.val) * c

theorem charge_nonneg (i : Fin 9) (x : ℕ) {c : ℚ} (hc : 0 ≤ c) :
    0 ≤ w.charge j early b i x c := by
  unfold charge
  split
  · exact mul_nonneg (excess_nonneg _ _) hc
  exact le_rfl

theorem sum_charge (N : ℕ) (i : Fin 9) {c : ℚ} (hc : 0 ≤ c) (real : w.Realizes j b) :
    ∑ x : Fin N, w.charge j early b i x.val c ≤ (2^(i.val+1)-1) * intensity j b c := by
  by_cases before : b.role.date < j.val
  · have zero (x : Fin N) : w.charge j early b i x.val c = 0 := by
      unfold charge
      split
      · have no : ¬Eligible (w.first j early i x.val) b := by
          intro h
          have e := h.1
          change j.val+1+i.val < b.role.date at e
          omega
        rw [excess,if_neg no,zero_mul]
      rfl
    simp_rw [zero,sum_const_zero]
    exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (mul_nonneg (rho_nonneg _) hc)
  have h : Physical j i b (!(w.dir j.val)) (w.sibling j.val)
      (fun x : Fin N => w.charge j early b i x.val c) c := by
    intro x nz
    dsimp only [charge] at nz ⊢
    split at nz
    · rename_i inx
      rw [if_pos inx]
      exact ⟨by exact_mod_cast inx.1,by unfold size;exact_mod_cast inx.2,
        w.first j early i x.val,rfl,w.first_point j i x.val,left_ne_zero_of_mul nz,le_rfl⟩
    contradiction
  refine h.column_bound (n := b.role.date-j.val) (by omega) early ?_ hc
  intro eq
  rw [eq]
  exact w.offset_ten early real eq

theorem small_column (a : Fin 3) {c : ℚ} (hc : 0 ≤ c) (real : w.Realizes j b) :
    ∑ x : Fin 257, w.charge j early b ⟨6+a.val,by omega⟩ x.val c ≤
      Small.factor a * intensity j b c := by
  have e := w.sum_charge j early b 257 ⟨6+a.val,by omega⟩ hc real
  simpa only [Small.factor,show 6+a.val+1 = 7+a.val by omega] using e

theorem large_column (a : Fin 3) {c : ℚ} (hc : 0 ≤ c) (real : w.Realizes j b) :
    ∑ x : Fin 33, w.charge j early b ⟨3+a.val,by omega⟩ x.val c ≤
      Large.units a * intensity j b c := by
  have e := w.sum_charge j early b 33 ⟨3+a.val,by omega⟩ hc real
  simpa only [Large.units,show 3+a.val+1 = 4+a.val by omega] using e

#print axioms small_column
#print axioms large_column
end Target
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns
