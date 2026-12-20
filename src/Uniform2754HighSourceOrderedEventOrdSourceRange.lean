import Uniform2754HighSourceOrderedEventOrdSourceBand
import Uniform2754HighSourceOrderedEventOrdSourcePhysical

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

variable {a g charges : ℕ}
    (rows : Code.Rows (first a g) (level a g) (lengthAt a g) charges 0 2049)

theorem range_quote {tc G x j lo n upper : ℕ}
    (h : Code.Band rows.get upper lo n) (hj : j < 26)
    (hl : lo ≤ startAt (baseSibling tc G g) x (first a g) (level a g))
    (hr : startAt (baseSibling tc G g) x (first a g) (level a g) + 2^width G g ≤ lo+n) :
    quote rows tc G x j ≤ Code.field upper 49 j := by
  unfold quote
  obtain ⟨i,hi,he⟩ := maximum_attained (lookup rows j) (width G g)
    (startAt (baseSibling tc G g) x (first a g) (level a g))
  rw [he]
  exact h _ (by omega) (by omega) j hj

theorem range_bound {tc G v q j lo n upper x : ℕ}
    (ha : a ≤ 6) (hg : g < a+10) (hG : a < G)
    (hc : Compatible tc G g v) (hj : j < 26) (he : chargeTest q (Code.field charges 96 j))
    (h : Code.Band rows.get upper lo n)
    (hl : lo ≤ startAt (baseSibling tc G g) x (first a g) (level a g))
    (hr : startAt (baseSibling tc G g) x (first a g) (level a g) + 2^width G g ≤ lo+n)
    (depth : ℕ) :
    min 1 (siblingCost a g v x (charge (4*(q:ℚ)/2048) depth)) ≤
      (Code.field upper 49 j : ℚ)/2^48 := by
  apply (quote_bound rows ha hg hG hc hj he x depth).trans
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (range_quote rows h hj hl hr)) (by positivity)

#print axioms range_bound
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
