import Uniform2754IncompleteD1FinalMove
import Uniform2754IncompleteD1ExactLayer

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def terminalMove (s : State) (extra w : ℕ) : Move :=
  ⟨s.center+extra,false,0,s.pending,.old,w,s.center+2,false⟩

def terminalClass (s : State) :=
  (s.count,min s.count ((s.flags.testBit 3 || s.center != 0 || s.pending).toNat +
    (s.flags.testBit 2).toNat + (s.flags.testBit 1).toNat))

theorem terminalFlag (r : Row) : flag r r.last = 8 := by
  unfold flag Row.block
  rw [show (r.last+12-r.last/4*4)/4 = 3 by omega]

theorem terminalTarget (r : Row) (s : State) (extra w : ℕ) (he : s.pending = false → extra = 0) :
    finalClass (target r r.last s s.marks (terminalMove s extra w)) = terminalClass s := by
  have a : r.start ≤ r.last := by unfold Row.start Row.block; split <;> omega
  have b : r.block ≤ r.last := by unfold Row.block; omega
  have b₁ : Nat.testBit 8 1 = false := rfl
  have b₂ : Nat.testBit 8 2 = false := rfl
  have b₃ : Nat.testBit 8 3 = true := rfl
  cases hp : s.pending
  · have eq := he hp
    by_cases h : s.center = 0
    · simp [finalClass,highCount,target,terminalMove,terminalClass,a,b,hp,h,eq]
    simp [finalClass,highCount,target,terminalMove,terminalClass,a,b,terminalFlag,hp,eq,
      Nat.testBit_or,b₁,b₂,b₃,bne_iff_ne.mpr h]
  simp [finalClass,highCount,target,terminalMove,terminalClass,a,b,terminalFlag,hp,Nat.testBit_or,b₁,b₂,b₃]

#print axioms terminalTarget
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
