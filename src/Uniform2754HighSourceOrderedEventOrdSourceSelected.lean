import Uniform2754HighSourceOrderedEventOrdSourceSelection
import Uniform2754HighSourceOrderedEventOrdSourceRange

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

variable {a g charges : ℕ}
    (rows : Code.Rows (first a g) (level a g) (lengthAt a g) charges 0 2049)
    (sel : Code.Selection rows.get)

def address (tc G x : ℕ) := startAt (baseSibling tc G g) x (first a g) (level a g)

theorem selected {tc G v q j x : ℕ}
    (ha : a ≤ 6) (hg : g < a+10) (hG : a < G)
    (hc : Compatible tc G g v) (hj : j < 26) (he : chargeTest q (Code.field charges 96 j))
    (hs : sel.accepts (address (a := a) (g := g) tc G x) (width G g) = true) (depth : ℕ) :
    min 1 (siblingCost a g v x (charge (4*(q:ℚ)/2048) depth)) ≤
      ((sel.choose (address (a := a) (g := g) tc G x) (width G g)).price j : ℚ)/2^48 := by
  let e := sel.choose (address (a := a) (g := g) tc G x) (width G g)
  have hi := e.interval (s := address (a := a) (g := g) tc G x) (b := width G g) hs
  exact range_bound rows ha hg hG hc hj he e.valid hi.1 hi.2 depth

#print axioms selected
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
