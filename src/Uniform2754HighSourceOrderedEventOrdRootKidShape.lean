import Uniform2754HighSourceOrderedEventOrdAdjRootWindow
/-!
Shape facts of the two root kids in plain `cc`.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Stacks on `OrdAdjRootWindow` (integrated): imports it only (it brings `cc`, `cc_step`, `step`, `kids`).
* `rootkids_cc_two` : the two root kids `step p false`, `step p true` of one parent have `cc` differing by exactly `2`.
* `rootkids_not_adjacent` : so they are never `cc`-adjacent (shape (c) of the touch rows cannot occur).
* `adj_rootset_window` : set form of `adj_root_parent_window`: `R` any set of root kids of the parent `p` (so `R` has the two kids at most),
  a kid `z` of `S` with `cc z = cc r + e`, `e = 1` or `-1`, `r in R`: some parent `x in S` has `cc x - cc p` in `1023 .. 1026`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem rootkids_cc_two (p : Site) : cc (step p false) = cc (step p true) + 2 := by
  rw [cc_step, cc_step]
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one]
  ring

theorem rootkids_not_adjacent (p : Site) :
    cc (step p false) ≠ cc (step p true) + 1 ∧ cc (step p false) ≠ cc (step p true) - 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [rootkids_cc_two] at h
    have h1 : (1 : ZMod 2049) = 0 := by linear_combination h
    exact absurd h1 (by decide)
  · rw [rootkids_cc_two] at h
    have h3 : (3 : ZMod 2049) = 0 := by linear_combination h
    exact absurd h3 (by decide)

theorem adj_rootset_window {S : Finset Site} {R : Finset Site} {p : Site}
    (hR : ∀ r ∈ R, ∃ b, r = step p b) {z r : Site} (hz : z ∈ kids S) (hr : r ∈ R)
    (e : ZMod 2049) (he : e = 1 ∨ e = -1) (h : cc z = cc r + e) :
    ∃ x ∈ S, cc x - cc p = 1023 ∨ cc x - cc p = 1024 ∨ cc x - cc p = 1025 ∨ cc x - cc p = 1026 := by
  obtain ⟨b, rfl⟩ := hR r hr
  exact adj_root_parent_window p b hz e he h

#print axioms rootkids_cc_two
#print axioms rootkids_not_adjacent
#print axioms adj_rootset_window

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
