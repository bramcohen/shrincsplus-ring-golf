import Uniform2754IncompleteWaveMaskScheme
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteSlots (Weight row)

def bandFee (w : Weight) (m : ℕ) (E F : Finset (Fin n)) (l : ℕ) : ℚ≥0 :=
  if Disjoint E F ∧ E.card+F.card = m ∧ E.card = (if w.e then m else 0) then
    ∑ R ∈ (E ∪ F).powersetCard l, (w.n:ℚ≥0)^((E ∪ F).card-R.card) * unitReturn w ^ R.card
  else 0

theorem bandFeeLe (w : Weight) (m : ℕ) (E F : Finset (Fin n)) (l : ℕ) :
    bandFee w m E F l ≤ labeled (row w m) E.card F.card l := by
  unfold bandFee
  by_cases h : Disjoint E F ∧ E.card+F.card = m ∧ E.card = (if w.e then m else 0)
  · rw [if_pos h]
    obtain ⟨dis,tot,he⟩ := h
    have size : (E ∪ F).card = m := (card_union_of_disjoint dis).trans tot
    by_cases le : l ≤ (E ∪ F).card
    · rw [rowSubset _ _ le,size,labeled,tot]
      have order : (E.card.factorial : ℚ≥0) * F.card.factorial = m.factorial := by
        cases h : w.e <;> simp only [h,Bool.false_eq_true,↓reduceIte] at he
        · rw [he,show F.card = m by omega]
          simp
        rw [he,show F.card = 0 by omega]
        simp
      rw [order,he]
    rw [powersetCard_eq_empty.mpr (Nat.lt_of_not_ge le),sum_empty]
    exact zero_le
  rw [if_neg h]
  exact zero_le

#print axioms bandFeeLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
