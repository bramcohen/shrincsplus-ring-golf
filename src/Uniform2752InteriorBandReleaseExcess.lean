import Uniform2752InteriorBandReleaseCount
import Uniform2752InteriorBandEdges

/-! For a released D, O or X record a positive excess can
only be charged to its own reachable edge. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Finset BandSites
set_option autoImplicit false

theorem reach_of_fiber {x d z : ℕ} (h : (fiber (2^d*x) (2^d) z).Nonempty) :
    reaches x d z := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨mem,eq⟩ := mem_filter.mp ha
  obtain ⟨lo,hi⟩ := mem_Ico.mp mem
  have cast : ((2^d*x : ℕ) : ℤ) = size d*x := by simp [size]
  have pow : ((2^d : ℕ) : ℤ) = size d := by simp [size]
  refine ⟨(a : ℤ) - size d*x,by omega,by omega,?_⟩
  unfold same
  omega

def transition (x y : Site) := released (2^(y.role.date-x.role.date)*x.point.val)
  (y.role.date-x.role.date) y.point.val

theorem edge_cap {x y : Site} (before : x.role.date < y.role.date)
    (fit : y.role.date ≤ x.role.date + 10 →
      reaches x.point.val (y.role.date-x.role.date) y.point.val →
      ∃ t, x.role.root = some t ∧ t.val + (if y.role = .guard then 9 else 10) ≤ y.role.date) :
    transition x y ≤ 1 + excess x y := by
  by_cases long : 11 ≤ y.role.date - x.role.date
  · exact (long_lag _ _ _ long).trans (le_add_of_nonneg_right (excess_nonneg _ _))
  by_cases reach : reaches x.point.val (y.role.date-x.role.date) y.point.val
  · have hi : y.role.date ≤ x.role.date + 10 := by omega
    have yes : Eligible x y := ⟨before,hi,fit hi reach,reach⟩
    rw [excess,if_pos yes]
    refine (short_lag (2^(y.role.date-x.role.date)*x.point.val) (y.role.date-x.role.date) y.point.val (by omega)).trans_eq ?_
    ring
  have empty : fiber (2^(y.role.date-x.role.date)*x.point.val)
      (2^(y.role.date-x.role.date)) y.point.val = ∅ :=
    not_nonempty_iff_eq_empty.mp (fun h => reach (reach_of_fiber h))
  have zero : transition x y = 0 := by simp [transition,released,empty]
  rw [zero]
  exact add_nonneg zero_le_one (excess_nonneg _ _)

#print axioms edge_cap
end Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
