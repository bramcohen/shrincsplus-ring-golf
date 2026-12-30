import Uniform2752LargeFirstFiber

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace Refresh
open Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)

theorem rebuild (k : Fin 3) (x : Ticket) (v : Vector11) :
    rerank k x v = (x.1,Paths.splitRanks.symm (v,(Paths.splitRanks x.2).2)) := by
  apply (draw k).injective
  rw [draw_rerank]
  change ((sample k x).1,v,(sample k x).2.2) =
    sample k (x.1,Paths.splitRanks.symm (v,(Paths.splitRanks x.2).2))
  simp only [sample,Event.owner,Event.turn,Equiv.apply_symm_apply]

theorem path_fixed (k : Fin 3) (x : Ticket) (v : Vector11) :
    Event.path k (rerank k x v) = Event.path k x := by
  rw [rebuild]
  simp only [Event.path,Event.owner,Event.turn]
  delta Event.turn
  rfl

variable {q : ℕ}

def helpers (k : Fin 3) (a : Bucket q) (v : Pool (Option (Fin q)) Ranks) : Bucket q :=
  fun l => rerank k (a l) (v (some l))

theorem tapes_fixed (k : Fin 3) (a : Bucket q) (v : Pool (Option (Fin q)) Ranks) :
    Event.tapes k (helpers k a v) = Event.tapes k a := by
  have eq : helpers k a v = fun l =>
      ((a l).1,Paths.splitRanks.symm (v (some l),(Paths.splitRanks (a l).2).2)) :=
    funext fun _ => rebuild ..
  rw [eq]
  simp only [Event.tapes,Event.path,Event.owner,Event.turn]
  delta Event.turn
  rfl

theorem terminal_fixed (k : Fin 3) (a : Bucket q) (v : Pool (Option (Fin q)) Ranks) :
    Event.terminal k ∘ helpers k a v = Event.terminal k ∘ a :=
  funext fun _ => end_rerank ..

theorem selected_fixed (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool)
    (a : Bucket q) (r : Ticket) (v : Pool (Option (Fin q)) Ranks) :
    selected P k j b (helpers k a v) (rerank k r (v none)) = selected P k j b a r := by
  unfold selected firstFrame
  rw [tapes_fixed,path_fixed]

end Refresh

namespace Refresh
open Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def offCenter (p : Tapes (Fin q)) (w : Path) (s : ℕ) :=
  ∃ l, p.pos l s ≠ w.site s ∧ ∃ b, step (p.pos l s) b = Sibling w s

def request (p : Tapes (Fin q)) (w : Path) (j s : ℕ) :=
  if s < j then offCenter p w s ∨ Immediate p w s
  else if s = j then True else
    offCenter p w s ∨ Joined p (45-s) (s+1) (Sibling w s)

theorem need {k : Fin 3} {a : Bucket q} {r : Ticket} {j s : ℕ}
    (hit : prefixOK k j a r) (hs : s < 44) (no : unpaid k a r s) :
    request (Event.tapes k a) (Event.path k r) j s := by
  unfold request
  split
  · next lt => exact prior_contact hit lt no
  split
  · trivial
  rcases hit.1.1 s hs with h|h
  · exact Or.inr h
  obtain ⟨l,e,rank⟩ := h
  exact Or.inl ⟨l,fun c => no ⟨l,c,Or.inr rank⟩,_,e⟩

def tests (k : Fin 3) (j : ℕ) (t : Timeline) (a : Bucket q) (r : Ticket)
    (M : Fin 11 → Miss) :=
  Guard (Event.terminal k ∘ a) (Event.terminal k r) ∧
    ∀ z : Fin 11, Slots.pass j z (M z) (t.state z.castSucc) (t.state z.succ) ∧
      ∀ i ∈ M z, request (Event.tapes k a) (Event.path k r) j (4*z.val+i.val)

theorem required {k : Fin 3} {a : Bucket q} {r : Ticket} {j : ℕ}
    (hit : prefixOK k j a r) :
    tests k j (tapeRecord k a r j) a r (rawMask (unpaid k a r)) := by
  refine ⟨hit.1.2,fun z => ⟨physical_mask hit z,?_⟩⟩
  intro i hi
  exact need hit (by omega) (mem_filter.mp hi).2

theorem rerank_tests (k : Fin 3) (a : Bucket q) (r : Ticket) (j : ℕ) (t : Timeline)
    (v : Pool (Option (Fin q)) Ranks)
    (hit : prefixOK k j (helpers k a v) (rerank k r (v none)))
    (recEq : tapeRecord k (helpers k a v) (rerank k r (v none)) j = t) :
    tests k j t a r (projected k a r (select (label (participants k a r)) v)) := by
  have h := required hit
  have masks : rawMask (unpaid k (helpers k a v) (rerank k r (v none))) =
      projected k a r (select (label (participants k a r)) v) :=
    funext (projected_eq k a r v)
  unfold tests at h ⊢
  rw [recEq,masks,terminal_fixed,end_rerank,tapes_fixed,path_fixed] at h
  exact h

end Refresh

#print axioms Refresh.rebuild
#print axioms Refresh.selected_fixed
#print axioms Refresh.required
#print axioms Refresh.rerank_tests
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
