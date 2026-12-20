import Uniform2754HighSourceOrderedEventOrdSourceHitTotal
import Uniform2754HighSourceOrderedEventOrdSourceFlightCharge
import Uniform2754HighSourceOrderedEventOrdSourceLanding
import Uniform2754HighSourceTriple

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Reentry.Ordinary2754.Triple

theorem hit_single (u : Fin 3) (r s : Ticket) {j a g i x z : ℕ}
    (hs : occupied u r j (a,x) s) (hi : i < lengthAt a g)
    {y : Fin 2049} (hy : (firstFrame u r j).atSite (a+(level a g+i)) y
      (↑(sibling (targetChild u r j g)*2^(first a g+i)+z : ℕ)))
    (hz : z < 2^(first a g+i)) (c b : Bool)
    (hne : (Event.path u s).site (j+1+a+(level a g+i)) ≠ y)
    (he : step ((Event.path u s).site (j+1+a+(level a g+i))) b =
      step y ((firstFrame u r j).turnBit c)) {q : ℚ} (hn : 0 ≤ q) (hu : q ≤ 1) :
    q^(if z+c.toNat = 0 ∨ z+c.toNat = 2^(first a g+i) then first a g+i+1 else first a g+i) ≤
      hitTotal u (firstFrame u r j) (j+1) a g (targetChild u r j g) (1024+x) q s := by
  have hc := flight_charge (t := j+1) (a := a) (k := level a g+i) (p := Event.path u s)
    (x := 1024+x) hs hy hz c b hne he hn hu
  unfold hitTotal
  apply le_trans hc
  apply single_le_sum _ (mem_range.mpr hi)
  intro l _
  unfold hitWeight
  split_ifs <;> positivity

#print axioms hit_single
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
