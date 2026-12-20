import Uniform2754HighSourceOrderedEventOrdSourceGeometry
import Uniform2754HighSourceOrderedEventOrdSourceLookup

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def siblingCost (a g v x : ℕ) (y : ℚ) :=
  ∑ i ∈ range (lengthAt a g),
    physical (first a g+i) (level a g+i)
      (residue (sibling v*2^(first a g+i)+1024) (x*2^(level a g+i))) y

theorem siblingCost_eq (a g v x : ℕ) (y : ℚ) :
    siblingCost a g v x y =
      estimate (first a g) (level a g)
        (startAt (sibling v) x (first a g) (level a g)) (lengthAt a g) y := by
  simp only [siblingCost,estimate,offset_eq]

variable {a g charges : ℕ}
    (rows : Code.Rows (first a g) (level a g) (lengthAt a g) charges 0 2049)

def quote (tc G x j : ℕ) :=
  maximum (lookup rows j) (width G g)
    (startAt (baseSibling tc G g) x (first a g) (level a g))

theorem quote_bound {tc G v q j : ℕ} (ha : a ≤ 6) (hg : g < a+10) (hG : a < G)
    (hc : Compatible tc G g v) (hj : j < 26) (he : chargeTest q (Code.field charges 96 j))
    (x h : ℕ) :
    min 1 (siblingCost a g v x (charge (4*(q:ℚ)/2048) h)) ≤
      (quote rows tc G x j : ℚ)/2^48 := by
  obtain ⟨r,hr,hs⟩ := starts hG hc x
  rw [siblingCost_eq,hs]
  exact lookup_bound rows (depths ha hg).1 (depths ha hg).2 hj he h _ _ r hr

#print axioms quote_bound
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
