import Uniform2752LargeFirstReadRowTie

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {G F N I : Type} {q h : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
  {S : Finset (Fin q)} {c : Change} {x : p.History k t c}

namespace Reads
variable [Fintype G] [Fintype F] [Fintype N] [DecidableEq G] [DecidableEq F] [DecidableEq N]
    (b : p.Reads k t r S c x I (Observations G F h) N)

def rowNumber := stableOrder (fun v => priority (b.loc v)) rowTie

def firstRank (g : G → Interval) (z : G) :=
  (beforeSet (localKey (fun a => priority (g a))) univ z).card

theorem reserved_first (g : G → Interval) (eq : ∀ a, b.point (.inl a) = g a) (z : G) :
    (reserved b.rowNumber (firstGroup G F h) (.inl z)).card = firstRank g z := by
  let i : G → Visits t c (Observations G F h) N := fun a => .inl (.inl a)
  have inj : Function.Injective i := fun _ _ e => Sum.inl.inj (Sum.inl.inj e)
  rw [reserved,if_pos (show Sum.inl z ∈ firstGroup G F h from mem_image_of_mem _ (mem_univ _)),
    firstGroup,image_image]
  exact local_before (fun v => priority (b.loc v)) rowTie i (fun a => priority (g a))
    (fun a => congrArg priority (eq a)) (fun _ => rfl) inj univ z

def runGroup (t : Timeline) (c : Change) (z : Fin 11) : Finset (Runs t c) :=
  univ.image (fun i => Sum.inl ⟨z,i⟩) ∪ univ.image (fun a => Sum.inr (Sum.inl ⟨z,a⟩))

def runRank (t : Timeline) (c : Change) (g : Runs t c → Interval) (a : Extras t c) :=
  (beforeSet (localKey (fun z => priority (g z))) (runGroup t c a.1) (.inr (.inl a))).card

theorem excluded_run (a : Extras t c) :
    excluded b.rowNumber a = runRank t c (p.runPoint k t r c x) a := by
  let i : Runs t c → Visits t c (Observations G F h) N := fun z => .inr (.inl z)
  have inj : Function.Injective i := fun _ _ e => Sum.inl.inj (Sum.inr.inj e)
  have group : groupAt t c (Observations G F h) N a.1 = (runGroup t c a.1).image i := by
    rw [runGroup,image_union,image_image,image_image]
    rfl
  rw [excluded,group]
  exact local_before (fun v => priority (b.loc v)) rowTie i
    (fun z => priority (p.runPoint k t r c x z)) (fun _ => rfl) (fun _ => rfl)
    inj _ (.inr (.inl a))

#print axioms reserved_first
#print axioms excluded_run
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
