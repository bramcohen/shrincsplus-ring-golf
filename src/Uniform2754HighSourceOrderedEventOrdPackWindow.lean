import Uniform2754HighSourceOrderedEventOrdPackScale
import Uniform2754HighSourceOrderedEventOrdMarkerEnclosure

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed
open Marker

variable (B : Marker.Block) (p : Phase) (H : Marker.Matrix) (v : ℕ → ℚ)
  (A : Res → Input) (r : ℕ)

/-- An entry of the free-helper table can be signed. Its positive and
negative parts are packed separately, with the same denominator. -/
structure Exact : Prop where
  pos : ∀ S, (A S).cap B.rates.length 16 (A S).plus
  neg : ∀ S, (A S).cap B.rates.length 16 (A S).minus
  marker : ∀ S i, i ≤ B.rates.length → (A S).a i = B.coeff (filterDays S p) i
  kernel : ∀ S j, j ≤ 16 → (A S).b j = H r S j
  tail : ∀ S j, j ≤ 16 → (A S).c j = v j

theorem price_total (h : Exact B p H v A r) :
    (∑ S, (A S).price B.rates.length 16) = B.upperSum p H v r := by
  unfold Marker.Block.upperSum
  apply sum_congr rfl
  intro S _
  rw [Input.price_eq _ _ _ (h.pos S) (h.neg S)]
  apply sum_congr rfl
  intro i hi
  rw [h.marker S i (Nat.le_of_lt_succ (mem_range.mp hi))]
  apply congrArg (B.coeff (filterDays S p) i * ·)
  apply sum_congr rfl
  intro j hj
  rw [h.kernel S j (Nat.le_of_lt_succ (mem_range.mp hj)),h.tail S _ (min_le_left _ _)]

#print axioms price_total
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
