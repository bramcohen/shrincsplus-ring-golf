import Uniform2754ChainRepairGapSurvivor
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {k : Fin 3} {z x : Core k} {b c : ℕ} {r : Choice}

def complete (b c : ℕ) (z x : Core k) :=
  if followsOn b c z x then copied b c z x else x

def Short (b c : ℕ) (z x : Core k) (r : Choice) :=
  if r.shape=.dark then
    ∀ t ≤ c,slot (routeOf k x) (routeOf k z) (4*b) t=.silent
  else r.shape.first ≤ c ∧
    if (r.shape.atSlot 3).live then survives b c z x r
    else r.shape.finalBit ≤ c+1 ∧ Choice.Matches (routeOf k x) (routeOf k z) (4*b) r

theorem completePrefix (z x : Core k) :
    Prefix (4*b+c+1) (routeOf k x) (routeOf k (complete b c z x)) := by
  unfold complete
  split
  · exact finishPrefix ..
  exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem currentEnd (hc : c<4) (m : Choice.Matches (routeOf k (complete b c z x))
      (routeOf k z) (4*b) r)
    (first : r.shape.first ≤ c) :
    (r.shape.atSlot 3).live=true ↔ followsOn b c z x := by
  have center : (r.run.atSlot c).live=true ↔ followsOn b c z x := by
    rw [←m.1.2 c hc,carry,sameCenter,←Nat.add_assoc,
      ←(completePrefix z x).1 _ le_rfl]
    rfl
  rw [Choice.finish m,←(current _ _ m.1).2]
  constructor
  · intro e
    apply center.mp
    rw [(current _ _ m.1).2] at e
    have v := m.1.1
    have l : r.run.first ≤ c := by
      cases r with
      | plain _ => exact first
      | muted i o t => simp [Choice.run,Run.atSlot,Event.live] at e
    cases u : r.run <;> simp only [u,Run.first,Run.atSlot,Run.valid] at v e l ⊢ <;>
      (try split_ifs at e ⊢) <;> first | rfl | contradiction | omega
  intro h
  rw [complete,if_pos h]
  unfold copied
  have q := (finishPrefix (u:=4*b+c+1) (v:=4*b+4) z x).1 _ le_rfl
  by_cases he : c=3
  · rw [show 4*(b+1)=4*b+c+1 by omega]
    exact q.symm.trans h
  obtain ⟨a,v⟩ := finishJoin (u:=4*b+c+1) (v:=4*b+4) z x h (4*b+3) (by omega) (by omega)
  rw [show 4*(b+1)=4*b+3+1 by omega,Path.follows,(routeOf k z).follows (4*b+3),a,v]

theorem shortActive (hc : c<4) (m : Choice.Matches (routeOf k (complete b c z x))
      (routeOf k z) (4*b) r) (first : r.shape.first ≤ c) : Short b c z x r := by
  have nd : r.shape≠.dark := by intro q;rw [q,Run.first] at first;omega
  rw [Short,if_neg nd]
  refine ⟨first,?_⟩
  by_cases e : followsOn b c z x
  · rw [if_pos ((currentEnd hc m first).mpr e)]
    exact ⟨e,by simpa only [complete,if_pos e] using m⟩
  rw [if_neg (mt (currentEnd hc m first).mp e)]
  have h : Choice.Matches (routeOf k x) (routeOf k z) (4*b) r := by
    simpa only [complete,if_neg e] using m
  refine ⟨?_,h⟩
  have ne : (r.run.atSlot c).live≠true := by
    change ¬ _ = true
    rw [←h.1.2 c hc,carry,sameCenter,←Nat.add_assoc];exact e
  have v := Choice.valid h
  cases r with
  | muted i o m => simp [Choice.shape,Run.first,Run.finalBit] at first ⊢;omega
  | plain r =>
    cases r <;> simp only [Choice.run,Choice.shape,Run.first,Run.finalBit,Run.atSlot,
      Run.valid] at v first ne ⊢ <;> (try split_ifs at ne) <;> first | contradiction | omega
#print axioms shortActive
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
