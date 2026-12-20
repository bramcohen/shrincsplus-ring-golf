import Uniform2754HighSourceOrderedEventOrdPackTotals

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed
variable {α : Type} [Fintype α] (P : α → PairData) (m n D B : ℕ)

theorem sum_pooled (h : Uniform P m n D B) (hl : 15 ≤ m+n) (F : ℕ → ℚ) :
    ∑ i, (P i).pay F = pooled P m n D B F := by
  have hs (f : ℕ → ℚ) :
      (∑ i, ∑ j ∈ range 16, ((P i).slot j : ℚ)*f j) =
        ∑ j ∈ range 16, (packedBin (key ∘ P) m n B j : ℚ)*f j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ m+n := by have := mem_range.mp hj; omega
    rw [←sum_mul,←Nat.cast_sum,sum_slots _ _ _ _ _ h j hj']
  have ht := hs (fun _ => 1)
  simp only [mul_one] at ht
  simp only [PairData.pay,h.scale,h.left,h.right,pooled]
  rw [←sum_div,sum_add_distrib,hs,←sum_mul,sum_sub_distrib,ht,←Nat.cast_sum,
    sum_total _ _ _ _ _ h]

#print axioms sum_pooled
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
