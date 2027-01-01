import Uniform2752LargeFirstTrialSites
import Uniform2752LargeFirstTrialTotal

/-! Recover the prescribed near marker and bit on individual
records even if the coefficient of a pick is zero. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Batch Donor UnionLaw Refresh Contacts.Sieve.Large
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

variable {q : ℕ} (P : Plan q) (k : Fin 3) (j : ℕ) (r : Ticket)
    (xs : List Arc) (a : Fin (P.len xs) → Contacts.Sieve.Small.Marker)
    (e : Contacts.Sieve.Small.Pick xs (List.ofFn a) ↪ Fin q)
    (d : Fin 6) (en : Enumerated xs) (tag : nearTag xs = d.val+1)
    (l : Fin q) (v : Draws k q)

include en tag in
theorem near_site (hit : hitMarker P k j r (nearTest d) xs a v l e) :
    (BoundaryFrame.frame (Event.path k r) j).atSite d.val
      ((bundle45 k v).pos l (j+1+d.val)) (1024+((2^d.val : ℕ) : ℤ)) := by
  have atMarker := hit.1 (.inl (tag_index en d tag).choose)
  obtain ⟨age,tip⟩ := (tag_index en d tag).choose_spec
  simp only [Contacts.Sieve.Small.age,Contacts.Sieve.Small.coordX,
    fixed_name P k j r xs a e d en tag l v hit,age,tip] at atMarker
  exact atMarker.2.2

theorem exit_live_of_test (b : Bool) (ok : exitTest k j r d b v l) :
    BoundaryFrame.exitShare (Event.path k r) j d (bundle45 k v) l b ≠ 0 := by
  unfold BoundaryFrame.exitShare
  split
  next hz => rw [if_pos (ok hz)]; exact one_ne_zero
  norm_num

#print axioms near_site
#print axioms exit_live_of_test
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
