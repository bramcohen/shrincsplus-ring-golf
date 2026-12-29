import Uniform2752InteriorBandInteriorColumns
import Uniform2752InteriorBandEdges

/-! Transport the physical first-marker excess into the oriented
frame used by the column estimates. Absent positions have weight zero. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Finset
open scoped Classical
set_option autoImplicit false

open BandSites

def coord (rev : Bool) (s : ℤ) (n : ℕ) (b : Site) :=
  orient rev s b.point.val (n-1) % 2049

theorem transfer {rev : Bool} {s x y z : ℤ} {i d : ℕ}
    (a : same (orient rev s x i) z) (r : reaches x d y) :
    reaches z d (orient rev s y (i+d) % 2049) := by
  obtain ⟨w,h,l,e⟩ := orientReach rev s i r
  refine ⟨w,h,l,?_⟩
  unfold same at *
  rw [Int.emod_emod,← e,Int.add_emod,Int.mul_emod,← a,← Int.mul_emod,← Int.add_emod]

variable {N n : ℕ} {w : Fin N → ℚ} {c : ℚ} {t : Slot} {i : Fin 9}
    {b : Site} {rev : Bool} {s : ℤ}

def Physical (t : Slot) (i : Fin 9) (b : Site) (rev : Bool) (s : ℤ)
    (w : Fin N → ℚ) (c : ℚ) : Prop :=
  ∀ j, w j ≠ 0 → 0 < (j.val : ℤ) ∧ (j.val : ℤ) < size i.val ∧
    ∃ a : Site, a.role = .first t i ∧
      same (orient rev s a.point.val i.val) (1024+j.val) ∧
      excess a b ≠ 0 ∧ w j ≤ excess a b * c

theorem Physical.supports (h : Physical t i b rev s w c) (date : b.role.date = t.val + n) :
    Supports i.val n (coord rev s n b) w c := by
  intro j nz
  obtain ⟨lo,hi,a,role,frame,e,le⟩ := h j nz
  have yes : Eligible a b := by
    by_contra no
    exact e (by rw [excess,if_neg no])
  rw [excess,if_pos yes] at le
  obtain ⟨l,r,_,reach⟩ := yes
  have source : a.role.date = t.val + 1 + i.val := by rw [role,Role.date]
  let d := b.role.date - a.role.date - 1
  have lag : b.role.date - a.role.date = d+1 := by unfold d; omega
  refine ⟨lo,hi,d,by omega,by omega,?_,?_⟩
  · rw [lag] at reach
    rw [coord,show n-1 = i.val + (d+1) by omega]
    exact transfer frame reach
  rw [lag,show 11-(d+1) = 10-d by omega] at le
  exact le

theorem Physical.column_bound (h : Physical t i b rev s w c) (date : b.role.date = t.val + n)
    (early : t.val ≤ 27) (dest : n = 10 → 1536 ≤ coord rev s n b) (c0 : 0 ≤ c) :
    ∑ j, w j ≤ (2^(i.val+1) - 1) * (rho n * c) := by
  by_cases lo : 10 ≤ n
  · exact column (by omega) lo (fun eq => ⟨dest eq,by unfold coord;omega⟩) c0 (h.supports date)
  have zero (j : Fin N) : w j = 0 := by
    by_contra nz
    obtain ⟨_,_,a,role,_,e,_⟩ := h j nz
    have own : a.role.root = some t := by rw [role,Role.root]
    have start := (donor_window own e).2.1
    split at start
    · rename_i guard
      rw [guard,Role.date] at date
      omega
    omega
  simp_rw [zero,sum_const_zero]
  exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (mul_nonneg (rho_nonneg _) c0)

#print axioms Physical.column_bound
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns
