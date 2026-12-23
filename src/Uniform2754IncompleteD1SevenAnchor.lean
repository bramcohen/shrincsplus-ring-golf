import Uniform2754IncompleteD1SevenCollect

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false
set_option exponentiation.threshold 512

theorem sevenChecked {u w : ℕ} {book : SevenBook}
    (hu : u = 16 ∨ u = 32 ∨ u = 64) (pad : 572 ≤ w)
    (ready : SevenReady ⟨u,28,7⟩ book) (z : ℕ × ℕ) (hb : z.1 ≤ 28) :
    let r : Row := ⟨u,28,7⟩
    anchorCost rankPrice r z ≤ (sevenPrice r book w z : ℚ) / 2^256 := by
  let r : Row := ⟨u,28,7⟩
  obtain ⟨b,h⟩ := z
  refine (sevenStart hu pad (b,h)).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sevenCollect (b:=b) ready rfl le_rfl hb,sevenPrice]
  dsimp only
  by_cases good : min b 1 = h
  · rw [if_pos good,if_pos good]
    refine le_trans (le_of_eq ?_) (ceilDiv_bound (sevenTotal r book w b)
      (by positivity : 0 < 2^470 * (r.lanes-b).factorial * r.lanes.factorial))
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  simp [good]

#print axioms sevenChecked
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
