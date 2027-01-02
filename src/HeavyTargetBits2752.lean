import HeavyHistoryBudget2752
import Alias29ContactsDeepSplit

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace Target
open GuardPower.Exchange

def window (j : ℕ) (hj : j < 36) : Fin 7 ↪ Fin 44 where
  toFun i := ⟨j+i.val,by omega⟩
  inj' := by
    intro i h e
    have a : j+i.val = j+h.val := congrArg Fin.val e
    exact Fin.ext (by omega)

def take (j : ℕ) (hj : j < 36) (x : Bits 44) : Bits 7 := x ∘ window j hj

def reflected (x : Bits 7) (i : Fin 6) := if !(x 0) then !(x i.succ) else x i.succ

theorem physical_bit (k : Fin 3) (r : Ticket) (j : ℕ) (hj : j < 36) (i : Fin 6) :
    reflected (take j hj (Reentry.draw k r).1.2) i =
      (firstFrame k r j).turnBit (Event.turn r (j+i.val+1)) := by
  simp only [Nat.add_assoc]
  rfl

theorem take_mean (j : ℕ) (hj : j < 36) (P : Bits 7 → ℚ) :
    avg (fun x => P (take j hj x)) = avg P := by
  have h := factor (window j hj) (fun _ : Bits 44 => (1:ℚ)) P (fun _ _ => rfl)
  simpa only [take,avgConst,one_mul] using h

theorem core_mean (k : Fin 3) (j : ℕ) (hj : j < 36) (P : Bits 7 → ℚ) :
    avg (fun x : Core k => P (take j hj x.2)) = avg P := by
  letI : Nonempty (Fin (Event.width k)) := ⟨⟨0,(Event.limits k).1⟩⟩
  rw [avgProd]
  simp only [take_mean j hj P,avgConst]

end Target

#print axioms Target.physical_bit
#print axioms Target.take_mean
#print axioms Target.core_mean
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
