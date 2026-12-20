import Uniform2754HighSourceOrderedEventOrdPackMerge

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed
variable {α : Type} [Fintype α] (P : α → PairData) (m n D B : ℕ)

structure Uniform : Prop where
  left : ∀ i, (P i).m = m
  right : ∀ i, (P i).n = n
  scale : ∀ i, (P i).D = D
  bound : merged (key ∘ P) m n 1 < B

theorem sum_slots (h : Uniform P m n D B) (j : ℕ) (hj : j ≤ m+n) :
    ∑ i, (P i).slot j = packedBin (key ∘ P) m n B j := by
  rw [merged_digit _ _ _ h.bound j hj]
  apply sum_congr rfl
  intro i _
  have hi : j ≤ (P i).m+(P i).n := by rw [h.left,h.right]; exact hj
  rw [PairData.slot,pair_read (P i).cap hi,h.left,h.right]
  rfl

theorem sum_total (h : Uniform P m n D B) :
    ∑ i, (P i).total = merged (key ∘ P) m n 1 := by
  rw [merged_eq]
  apply sum_congr rfl
  intro i _
  simp only [Function.comp_apply,key,PairData.total,mul_one,h.left,h.right]

def pooled (F : ℕ → ℚ) :=
  let t := packedBin (key ∘ P) m n B
  ((∑ i ∈ range 16, (t i : ℚ) * F i) +
    ((merged (key ∘ P) m n 1 : ℚ) - ∑ i ∈ range 16, (t i : ℚ)) * F 16) / (D:ℚ)^(m+n)

#print axioms sum_slots
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
