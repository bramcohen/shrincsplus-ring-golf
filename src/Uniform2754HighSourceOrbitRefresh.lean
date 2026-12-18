import Uniform2754HighSourceOrbitFlip
import Uniform2754HighSourceOwnership
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch Deck
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

variable (t : Fin 46) (c : ℕ)

def refillTail (x z : Ticket) := deal.symm (Deck.append t c (deal x) (deal z))
theorem returnTail (x z : Ticket) :
    refillTail t c (refillTail t c x z) (refillTail t c z x) = x := by
  simp only [refillTail,Equiv.apply_symm_apply,Deck.back,Equiv.symm_apply_apply]

def swapTail : Equiv.Perm (Ticket × Ticket) :=
  Function.Involutive.toPerm (fun w => (refillTail t c w.1 w.2,refillTail t c w.2 w.1))
    (fun _ => Prod.ext (returnTail t c _ _) (returnTail t c _ _))

def changedLast (x : Bucket 3) (z : Ticket) :=
  Function.update x 2 (refillTail t c (x 2) z)

theorem refreshed (F : Bucket 3 → ℚ) :
    avg (fun x => avg (fun z => F (changedLast t c x z))) = avg F := by
  have e := sameAvg (transport (n:=3) 2 (swapTail t c)) (fun z => F z.1)
  rw [avgProd,avgProd] at e
  simp only [avgConst] at e
  exact e

theorem edge (x z : Ticket) : Event.turn (refillTail t c x z) t.val = Event.turn x t.val := by
  change (deal (refillTail t c x z)).2.1 t = (deal x).2.1 t
  rw [refillTail,Equiv.apply_symm_apply]
  simp [Deck.append]

theorem preservedTail (x z : Ticket) : known t c (refillTail t c x z) x := by
  unfold known refillTail
  rw [Equiv.apply_symm_apply]
  exact ⟨rfl,fun j h => if_neg (not_lt.mpr h.le),fun j h => if_neg (not_le.mpr h)⟩

theorem forcedTail (x z : Ticket) : holds t c (refillTail t c x z) z := by
  unfold holds refillTail
  rw [Equiv.apply_symm_apply]
  exact ⟨fun j h => if_pos h,fun j h => if_pos h,rfl⟩
#print axioms refreshed
#print axioms forcedTail
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
