import Uniform2752InteriorHistoryTrace
import Uniform2752InteriorParamSource
import Uniform2752InteriorBandPhysicalBill

/-! JointDonorFlag2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Paths Batch Contacts.Cover Contacts.Sieve.Large
open Contacts.BandSites Contacts.Sieve.Columns.Fanout Uniform2752InteriorBandRates
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
variable {k : Fin 3} {q : ℕ}
theorem sideBound (x : Desc k q) (i : Nat) : sideBit x i ≤ 1 := by
  unfold sideBit
  split
  · dsimp only
    split <;> split <;> decide
  · decide

theorem enabledOfSide (x : Desc k q) (b t : Nat) (one : sideBit x (t/4) = 1) :
    enabled b (flag x b).val t := by
  intro lo hi
  let a := t/4
  change sideBit x a = 1 at one
  have e : b = a+1 ∨ b = a+2 ∨ b = a+3 := by unfold a; omega
  have h := sideBound x (a+1)
  have h' := sideBound x (a+2)
  have step (i : Nat) : (flag x (i+1)).val = (2*(flag x i).val+sideBit x i)%8 := rfl
  rcases e with rfl|rfl|rfl
  · rw [show a+1-t/4-1 = 0 by unfold a; omega,step a]
    rw [one]
    simp only [Nat.pow_zero,Nat.div_one]
    omega
  · rw [show a+2-t/4-1 = 1 by unfold a; omega,step (a+1),step a]
    rw [one]
    simp only [Nat.pow_one]
    omega
  · rw [show a+3-t/4-1 = 2 by unfold a; omega,step (a+2),step (a+1),step a]
    rw [one]
    rw [show (2:Nat)^2 = 4 by decide]
    omega

theorem enabledOfMask (x : Desc k q) (b t : Nat) (lt : t < 36)
    (off : t ≠ x.date.val)
    (on : (x.unresMask ⟨t/4,by omega⟩).val.testBit (t%4) = true) :
    enabled b (flag x b).val t := by
  apply enabledOfSide
  unfold sideBit
  rw [dif_pos (show t/4 < 9 by omega)]
  dsimp only
  rw [if_neg]
  intro eq
  rw [eq] at on
  split at on
  · rw [Nat.testBit_two_pow] at on
    have := of_decide_eq_true on
    omega
  · simp at on

#print axioms sideBound
#print axioms enabledOfSide
#print axioms enabledOfMask

theorem donorFlag (x : Desc k q) (a : Bucket q) (r : Ticket) (b t : ℕ)
    (Y : Contacts.BandSites.Site)
    (lag : Y.role.date-t ∈ lags (decide (Y.role = .guard)))
    (mask : x.unresMask = physicalMask k a r) (off : t ≠ x.date.val)
    (on : unresolved k a r t = true) : t < 36 ∧ enabled b (flag x b).val t := by
  have lt : t < 36 := by
    have h := (mem_Ico.mp lag).1
    have := Y.limit
    by_cases e : Y.role = .guard
    · simp [e,Role.date] at h
      omega
    · simp [e] at h
      omega
  refine ⟨lt,enabledOfMask x b t lt off ?_⟩
  rw [mask]
  have e := physicalBit k a r ⟨t/4,by omega⟩ ⟨t%4,by omega⟩
  dsimp only at e
  rw [show 4*(t/4)+t%4=t by omega] at e
  exact e.trans on

#print axioms donorFlag
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
