import Uniform2754HighSourceOrderedEventOrdWindowData

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace WindowRow
variable (B : WindowRow) (k : Fin 3) (b : Fin 11) (q m : ℕ)

/-- A history representing the unmarked helpers for one outcome.
The field 'away' records how many slots the padded calculation allows. -/
structure Slots (c : ℕ) where
  n : ℕ
  z : Population n
  size : n ≤ q
  count : clipped k (4*b.val) z = c
  away : n-c ≤ q-max c m
  front : B.phase ≠ none → n = q-m
  positive : 0 < probability (jointCell k b z)

variable {B k b q m} {c : ℕ}

theorem slot_bound {u v : ℕ → ℚ} (h : B.Checked k b q m u v)
    (hp : B.Padding k b q m v) (a : Mark) (s : B.Slots k b q m c) {pay : ℚ}
    (he : probability (jointCell k b s.z) * pay ≤
      weight (jointCell k b s.z) (evaluate k b (B.plan q v a))) :
    pay ≤ B.padded k b q m v a c := by
  have ht := he.trans (local_price k b s.z _ (B.valid k b q m h a s.size))
  rw [weight_const,price_clip] at ht
  have hc := s.count
  unfold clipped at hc
  rw [hc] at ht
  apply (le_of_mul_le_mul_left ht s.positive).trans
  apply hp _ (by rw [← hc]; exact min_le_left _ _) _ s.size _ s.away s.front a
  exact hc.symm.trans_le ((min_le_right _ _).trans (count_le k _ _))

#print axioms slot_bound
end WindowRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
