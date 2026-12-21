import Uniform2754ChainLateProofPairMean
import Uniform2754ChainLateProofFaceFee

/-! Connect the reflected offsets in the pair average to actual sites and fees. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover

theorem gapInvariant (flip a b c d : Bool) :
    (pairGap flip a b c d).natAbs = (pairGap a a b c d).natAbs := by
  unfold pairGap shift
  split_ifs <;> simp only [Int.natAbs_neg]

variable {k : Fin 3} {x y : Ticket} {t : ℕ} {b : Bool}

theorem pendingFee (j : ℕ)
    (ne : (Event.path k y).site (t+1) ≠ Sibling (Event.path k x) t)
    (h : Pair ((Event.path k y).site (t+1)) (Alias29.step (Sibling (Event.path k x) t) b)) :
    rawFactor k x y j (t+2) = (releaseFee
      (pairGap (Event.turn x t) (Event.turn x t) b
        (Event.turn x (t+1)) (Event.turn y (t+1))).natAbs : ℚ) := by
  have site := pairSite _ _ t j b ne h
  obtain ⟨lo,hi,_⟩ := gapCheck (!((Event.path k x).dir j)) ((Event.path k x).dir t)
    b ((Event.path k x).dir (t+1)) ((Event.path k y).dir (t+1))
  rw [faceFee (by omega) lo hi site,gapInvariant]
  rfl

theorem pendingJoins
    (ne : (Event.path k y).site (t+1) ≠ Sibling (Event.path k x) t)
    (h : Pair ((Event.path k y).site (t+1)) (Alias29.step (Sibling (Event.path k x) t) b)) :
    together k x y (t+2) ↔ b = Event.turn x t ∧
      Event.turn x (t+1) ≠ Event.turn x t ∧ Event.turn y (t+1) = Event.turn x t := by
  have site := pairSite _ _ t t b ne h
  obtain ⟨lo,hi,_⟩ := gapCheck (!((Event.path k x).dir t)) ((Event.path k x).dir t)
    b ((Event.path k x).dir (t+1)) ((Event.path k y).dir (t+1))
  have test : ∀ a b c d : Bool,
      pairGap (!a) a b c d = 0 ↔ b = a ∧ c ≠ a ∧ d = a := by decide +kernel
  exact (faceCenter (k:=k) (x:=x) (y:=y) (j:=t) (r:=t+2) lo hi site).trans
    (test _ _ _ _)

#print axioms pendingFee
#print axioms pendingJoins
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
