import Uniform2752LargeFirstReadGap
import Uniform2752RetainedPrefixSorted

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (S : Finset (Fin q)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (y : (z : Fin 11) → Naming q t c z)
    (fallback : Fin q) (v : Fin q → Donor.Tape45 (Event.width k))

variable (ok : p.Active k t r S c labels x y v)
include ok

local notation "name" => p.runLabel k t r S c labels x y fallback
local notation "visit" => p.runPoint k t r c x

theorem run_precedes (a b : Runs t c) (diff : a ≠ b) (eq : name a = name b)
    (le : (visit a).start ≤ (visit b).start) : preceding (visit a) (visit b) := by
  have stop := (p.run_separation k t r S c labels x y fallback v ok a b diff eq le).2
  rcases stop.lt_or_eq with lt|meet
  · exact Or.inl lt
  have dur := (p.run_times k t r c x b).2.1
  refine Or.inr ⟨meet,?_,dur⟩
  rcases b with i|i|i
  · rfl
  · have lt := lt_of_lt_of_eq (p.run_times k t r c x a).2.1 meet
    have close := p.run_close k t r S c labels x y fallback v ok a _ lt meet.ge
    rw [eq,(p.run_witness k t r S c labels x y fallback v ok (.inr (.inl i))).1] at close
    let d := (visit (.inr (.inl i))).start
    change Rank.adjacent (Event.path k r) d (Rank.arrivalSite (Event.path k r) d) at close
    unfold Rank.adjacent Rank.arrivalSite at close
    cases h : (Event.path k r).dir d <;> simp only [h,Bool.toNat_false,Bool.toNat_true] at close <;> omega
  · rfl

theorem run_apart (a b : Runs t c) (diff : a ≠ b) (eq : name a = name b) :
    preceding (visit a) (visit b) ∨ preceding (visit b) (visit a) := by
  rcases le_total (visit a).start (visit b).start with le|le
  · exact Or.inl (p.run_precedes k t r S c labels x y fallback v ok a b diff eq le)
  exact Or.inr (p.run_precedes k t r S c labels x y fallback v ok b a diff.symm eq.symm le)

#print axioms run_apart
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
