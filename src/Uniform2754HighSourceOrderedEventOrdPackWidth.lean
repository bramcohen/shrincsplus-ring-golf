import Uniform2754HighSourceOrderedEventOrdPackRadix

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed

def slotBits (q : ℕ) := 64 * ((11+55*q)/64+1)

theorem enough (b : Fin 11) (m n : ℕ) :
    poolBase b m n ≤ 2^slotBits (m+n) := by
  have hw : Fintype.card (WordIndex b) ≤ 2048 := by
    simp only [WordIndex,Fintype.card_fin]
    exact (Paths.limits b.val).2
  have hd : den b ≤ 2^55 := (Nat.mul_le_mul_right (2048^4) hw).trans (by decide)
  have he : 11+55*(m+n) < slotBits (m+n) := by unfold slotBits; omega
  apply Nat.succ_le_of_lt
  apply lt_of_le_of_lt _ (Nat.pow_lt_pow_right (by decide : 1 < 2) he)
  rw [pow_add (2:ℕ),pow_mul]
  exact Nat.mul_le_mul hw (Nat.pow_le_pow_left hd _)

theorem slot_le (q : ℕ) (h : q ≤ 53) : slotBits q ≤ 2944 := by
  unfold slotBits
  omega

#print axioms enough
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
