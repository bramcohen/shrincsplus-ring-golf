import Uniform2754IncompleteD1FourthBill

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem fourthChecked {u data : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64)
    (ok : fourthAudit u 28 data 58 = true) (z : ℕ × ℕ) :
    anchorCost rankPrice ⟨u,28,4⟩ z ≤ (fourthCap 28 data z : ℚ) / 2^256 := by
  refine (jumpAnchor (r:=⟨u,28,4⟩) le_rfl hu (by decide : 4 ≤ (27:ℕ)) le_rfl z).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [fourthEval rfl le_rfl]
  simp only [fourthCap]
  split
  · rename_i h
    have price := fourthEntry ok (2*z.1+z.2) (by omega)
    rw [show (2*z.1+z.2)/2 = z.1 by omega,show (2*z.1+z.2)%2 = z.2 by omega] at price
    rw [←price,fourthCost,div_div,←Nat.cast_ofNat (R:=ℚ) (n:=2),←Nat.cast_pow,←Nat.cast_mul]
    exact ceilDiv_bound _ (by positivity)
  simp

#print axioms fourthChecked
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
