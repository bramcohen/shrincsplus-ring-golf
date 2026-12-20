import Uniform2754IncompleteWaveNine
import Alias29ContactsSegment
import Alias29PinEndShift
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
open Terminal
open _root_.Uniform2754.IncompleteWord (liveLen)
variable {a w : Path} {B : ℕ} {u : Run}

theorem outNear {j : ℕ} (out : (Reentry.event a w j).out = true) :
    Near a w (j+1) := by
  have split : (Reentry.event a w j).central = true ∨ (Reentry.event a w j).arrival = true := by
    cases e : Reentry.event a w j <;> rw [e] at out <;> simp [Event.out,Event.central,Event.arrival] at *
  rcases split with center|aliasHit
  · have same := (startEq _ _ _ _).mp center
    refine ⟨((a.dir j).toNat : ℤ) - (w.dir j).toNat,?_,?_,?_⟩
    · rw [a.follows,w.follows,same]
      simp only [Geometry.same,step]
      omega
    all_goals cases a.dir j <;> cases w.dir j <;> decide
  exact Partial.shiftAlias (usedAlias _ _ ((arrivalEq ..).mp aliasHit))

theorem exitNear (m : Models a w B u) (used : u ≠ .dark) (gone : survives u = false) :
    endPos B u ≤ B+4 ∧ Near a w (endPos B u) := by
  have bounds := Run.span m.1 used
  have e : endPos B u = B+u.finalBit := by
    have h := m.1
    cases u <;> simp only [Run.valid,endPos,slotOf,spent,Run.finalBit,Option.getD,liveLen] at h ⊢ <;>
      try contradiction
    all_goals (try split_ifs) <;> omega
  rw [e]
  refine ⟨by omega,?_⟩
  have out := (Run.outOrLive m.1 used).resolve_left (by
    rw [lastSlot m.1,gone]
    simp)
  have h := (m.2 (u.finalBit-1) (by omega))
  have hit : (Reentry.event a w (B+(u.finalBit-1))).out = true := by
    change (slot a w B (u.finalBit-1)).out = true
    rw [h]
    exact out.1
  rw [show B+u.finalBit=B+(u.finalBit-1)+1 by omega]
  exact outNear hit

#print axioms exitNear
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
