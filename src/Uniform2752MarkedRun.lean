import Uniform2752MarkedFlow
import Alias29ContactsRun

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

def centralLabels {X : Type} [Fintype X] (p : X → Path) (w : Path) (s i : ℕ) :=
  univ.filter fun x => (p x).site (s+i) = w.site (s+i)

theorem central_run {X : Type} [Fintype X] [DecidableEq X] (p : X → Path)
    (w : Path) (s : ℕ) : single_run (centralLabels p w s) := by
  intro i j le hj x hi hnext
  have ci := (sameCenter (p x) w s i).mpr (mem_filter.mp hi).2
  have live := (sameCenter (p x) w s (j+1)).mpr (mem_filter.mp hnext).2
  rw [← carry] at live
  obtain ⟨u,_,_,run⟩ := centerRun (p x) w s i (by omega) ci
  refine mem_filter.mpr ⟨mem_univ _, (sameCenter (p x) w s j).mp ?_⟩
  rw [run j le hj] at live ⊢
  simp only [Run.atSlot] at live ⊢
  split_ifs at live ⊢ <;> simp_all only [Event.live,Event.central,Bool.false_eq_true]

#print axioms central_run
end
end Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
