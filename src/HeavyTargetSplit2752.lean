import HeavyTargetBits2752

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

def turnAt (x : Bits 7) (i : ℕ) := reflected x ⟨i%6,by omega⟩

def zeros (x : Bits 7) : ℕ → Bool
  | 0 => true
  | i+1 => zeros x i && !(turnAt x i)

def firstOne (x : Bits 7) (i : ℕ) := zeros x i && turnAt x i

theorem zeros_iff (x : Bits 7) (d : ℕ) :
    zeros x d = true ↔ ∀ i < d, turnAt x i = false := by
  induction d with
  | zero => simp [zeros]
  | succ d ih => simp [zeros,ih,Nat.forall_lt_succ_right]

theorem split_one (x : Bits 7) (d : ℕ) :
    (∑ i ∈ range d, (firstOne x i).toNat) + (zeros x d).toNat = 1 := by
  induction d with
  | zero => simp [zeros]
  | succ i ih =>
    have step : (firstOne x i).toNat + (zeros x (i+1)).toNat = (zeros x i).toNat := by
      rw [firstOne,zeros]
      cases zeros x i <;> cases turnAt x i <;> rfl
    rw [sum_range_succ,Nat.add_assoc,step,ih]

theorem zero_count : ∀ i : Fin 6,
    (univ.filter fun x : Bits 7 => zeros x (i.val+1)).card * 2^(i.val+1) = 128 := by
  decide +kernel

theorem first_count : ∀ i : Fin 6,
    (univ.filter fun x : Bits 7 => firstOne x i.val).card * 2^(i.val+1) = 128 := by
  decide +kernel

end Target

#print axioms Target.zeros_iff
#print axioms Target.split_one
#print axioms Target.zero_count
#print axioms Target.first_count
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
