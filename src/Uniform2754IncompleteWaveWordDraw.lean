import Uniform2754IncompleteWavePrior
import Uniform2754IncompleteWaveOrder
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteSlots (slotsOf)
variable {k : Fin 3} {w : Path} {b : Bucket n} {B m : ℕ} {C : Finset (Fin n)} {good : Bool}

def brokenSlot (p : Tapes (Fin n)) (w : Path) (s : ℕ) :=
  Joined p (46-(s+1)) (s+1) (Sibling w s) ∧ ¬Visited p (s+1) (Sibling w s)

theorem wordDraw (small : n ≤ 28) (branch : B = 28 ∨ B = 32) (hm : m < 16)
    (live : activeSet k w b B C)
    (broken : ∀ i ∈ slotsOf m, brokenSlot (Event.tapes k b) w (B+i))
    (silent : good = true → ∀ i ∈ slotsOf m, i < 3 → ∀ a,
      (Reentry.event (Event.path k (b a)) w (B+i+1)).arrival = false)
    (pen : ℚ≥0) (K : Finset (Fin n) → ℚ≥0)
    (next : ∀ X ⊆ Cᶜ, earlier (Event.tapes k b) w B (slotsOf m) X → 1 ≤ K X) :
    1 ≤ (repairs capacity28 B 28 pen good m C.card).draw
      (siteTest (Event.tapes k b) w B) Cᶜ K := by
  apply maskDraw _ _ _ _ _ _ _ _ _ (earlier (Event.tapes k b) w B)
    (by simp [earlier]) _ _ next
  intro pre i L eq X sub ok
  obtain ⟨mem,hi,lt⟩ := slotOrder hm pre L eq
  obtain ⟨used,prior⟩ := priorOwners live L lt ok
  obtain ⟨joined,miss⟩ := broken i mem
  rw [Nat.add_assoc B i 1] at joined miss
  have win (inner : Bool) (enabled : inner = true → good = true ∧ i < 3) :
      WindowOK (Event.tapes k b) w B (i+1) (C.card+X.card) inner (Cᶜ \ X) := by
    have e : inner = true → i < 3 := fun h => (enabled h).2
    refine ⟨small,by omega,by omega,?_,?_,fun h => by have := e h; omega,
      fun h => by have := e h; omega,used,?_⟩
    · rw [←Nat.add_assoc,Nat.add_sub_cancel,Nat.add_assoc]
      exact joined
    · rw [←Nat.add_assoc,Nat.add_sub_cancel,Nat.add_assoc]
      exact miss
    intro a out
    have h := conflictLimit (B:=B) (r:=B+i) (inner:=inner) (by omega) (by omega)
      (prior a out) (fun h => silent (enabled h).1 i mem (e h) a)
    rw [show B+i+1-B = i+1 by omega,Nat.add_assoc] at h
    rw [←Nat.add_assoc,Nat.add_sub_cancel,Nat.add_assoc]
    exact h
  rw [Nat.add_assoc B i 1]
  apply siteSlot (win false (by simp)) (fun g l => win true (fun _ => ⟨g,by omega⟩))
  intro Y _ add
  rw [if_pos]
  intro a ha
  rcases mem_union.mp ha with hx | hy
  · obtain ⟨j,mj,u⟩ := ok a hx
    exact ⟨j,List.mem_cons_of_mem _ mj,u⟩
  exact ⟨i,List.mem_cons_self,add a hy⟩

#print axioms wordDraw
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
