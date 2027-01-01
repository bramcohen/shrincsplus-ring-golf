import HeavyGuardBits2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace GuardPower
open Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts PhysicalRanks

open FastPairs

theorem charge_eq (y : Column) (c n : ℕ) :
    (count (inner y) (outer y) c n : ℚ) =
      ∑ m : Contacts.Masks.Mask, Contacts.Masks.sign m *
        (FastPairs.mono c n (centerAt y m 0) (offAt y m) : ℚ) := by
  have e : ((count (inner y) (outer y) c n : ℤ) : ℚ) =
      (recover (powers (inner y) (outer y) c n) ∅ : ℚ) := by
    rw [signed_eq,count_eq]
  rw [Int.cast_natCast] at e
  rw [e,← Equiv.sum_comp bits,recover,compl_empty,powerset_univ,Int.cast_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [empty_union,powers,inner_eq,outer_eq,sign_eq]
  unfold FastPairs.mono
  push_cast
  <;> rfl

theorem fast (c n : ℕ) :
    (allCounts c n : ℤ) = evaluate (FastPairs.mono c n) 165 := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_natCast,allCounts,Nat.cast_sum,signedCount]
  exact sum_congr rfl fun y _ => charge_eq y c n

theorem fast_nat (c n : ℕ) :
    allCounts c n = (evaluate (FastPairs.mono c n) 165).toNat := by
  rw [← fast,Int.toNat_natCast]

#print axioms charge_eq
#print axioms fast
#print axioms fast_nat
end GuardPower
end
end Uniform2752.Heavy.Middle
