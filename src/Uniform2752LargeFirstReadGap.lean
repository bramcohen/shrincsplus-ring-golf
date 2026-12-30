import Uniform2752LargeFirstReadPredecessor
import Uniform2752LargeFirstReadClose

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

theorem run_close (a : Runs t c) (d : ℕ)
    (lo : (visit a).start < d) (hi : d ≤ (visit a).finish) :
    Rank.adjacent (Event.path k r) d ((paths45 k v (name a)).site d).val := by
  rcases a with i|i|i
  · have h := (p.entering_lineup k t r S c labels x y fallback v ok i.1).2.2.2.entries i.2
    exact h.close d lo.le hi
  · have h := (p.entering_lineup k t r S c labels x y fallback v ok i.1).2.2.2.extras i.2
    exact h.close d lo hi
  obtain ⟨j,h⟩ := (p.entering_lineup k t r S c labels x y fallback v ok i.1).2.2.2.fixed _
    (p.fixed_eq k t r S c labels x y fallback v ok i)
  have eq : j = i.2 := by
    have le : must (compulsory c i.1) ≤ 1 := by unfold must; split <;> omega
    exact Fin.ext (by omega)
  subst j
  exact h.close d lo hi

theorem run_gap (a : Runs t c) (d : ℕ)
    (lo : (visit a).start < d)
    (far : ¬ Rank.adjacent (Event.path k r) d ((paths45 k v (name a)).site d).val) :
    (visit a).finish < d :=
  lt_of_not_ge fun le => far (p.run_close k t r S c labels x y fallback v ok a d lo le)

theorem entry_gap (a : Runs t c) (i : Entries t)
    (hit : name a = name (.inl i)) (lo : (visit a).start < (visit (.inl i)).start)
    (hi : (visit (.inl i)).start ≤ (visit a).finish) :
    (visit a).finish = (visit (.inl i)).start ∧ (visit a).dst = (visit (.inl i)).src := by
  have diff : a ≠ .inl i := fun eq => by rw [eq] at lo; exact lt_irrefl _ lo
  have finish := le_antisymm
    (p.run_separation k t r S c labels x y fallback v ok a _ diff hit lo.le).2 hi
  have endSite := (p.run_witness k t r S c labels x y fallback v ok a).2.1
  rw [hit,finish] at endSite
  exact ⟨finish,endSite.symm.trans (p.run_witness k t r S c labels x y fallback v ok (.inl i)).1⟩

#print axioms run_gap
#print axioms entry_gap
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
