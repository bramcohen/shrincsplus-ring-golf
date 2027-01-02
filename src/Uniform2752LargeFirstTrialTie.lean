import Uniform2752LargeFirstTrialOverlap

/-! A repeated position at an arrival is resolved using the
record's existing label and bit. No free case creates a tie. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset Contacts Donor Paths Refresh Contacts.Sieve.Large Contacts.Sieve.Small
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {q : ℕ} (P : Plan q) (k : Fin 3) (j : ℕ) (r : Ticket)
    (xs : List Arc) (a : Fin (P.len xs) → Marker)
    (e : Contacts.Sieve.Small.Pick xs (List.ofFn a) ↪ Fin q)
    (en : Enumerated xs) (pos : ∀ y ∈ List.ofFn a, inside y)
    (v : Draws k q) (i : Contacts.Sieve.Small.Pick xs (List.ofFn a))

include en pos

theorem zero_apart {L : Type} (keep : L → (xs : List Arc) → Fin xs.length → Fin q → Prop)
    (l : L) (tag : nearTag xs = 0) (hit : hitMarker P k j r keep xs a v l e)
    (s : ℕ) (date : s = j+1+age xs (List.ofFn a) i) :
    ((bundle45 k v).pos (e i) s).val ≠ siteA (Event.path k r) s := by
  subst s
  intro tie
  have pair := BoundaryFrame.arrival_endpoint i (hit.1 i) tie
  have h := BoundaryFrame.tag_of_hit en pos i pair.1
  omega

theorem near_tie (d : Fin 6) (tag : nearTag xs = d.val+1) (l : Fin q)
    (hit : hitMarker P k j r (nearTest d) xs a v l e)
    (b : Bool) (live : exitTest k j r d b v l)
    (s : ℕ) (date : s = j+1+age xs (List.ofFn a) i)
    (tie : ((bundle45 k v).pos (e i) s).val = siteA (Event.path k r) s) :
    s = j+1+d.val ∧ e i = l ∧ BoundaryFrame.initialZeros (Event.path k r) j (d.val+1) ∧
    BoundaryFrame.enters (bundle45 k v) (Event.path k r) (e i) s = b := by
  subst s
  obtain ⟨eq,ageEq,run⟩ := BoundaryFrame.arrival_named en pos i d tag (hit.1 i) tie
  have label := (congrArg e eq).trans (fixed_name P k j r xs a e d en tag l v hit)
  refine ⟨by rw [ageEq],label,run,?_⟩
  rw [ageEq,label]
  exact live run

#print axioms zero_apart
#print axioms near_tie
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
