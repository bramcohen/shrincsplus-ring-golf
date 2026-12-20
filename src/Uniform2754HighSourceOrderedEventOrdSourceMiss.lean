import Uniform2754HighSourceOrderedEventOrdSourceClock
import Uniform2754HighSourceOrderedEventOrdSourceCovered
import Uniform2754HighSourceOrderedEventOrdIntegerMiss

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def chargeQ (c : Code.Clock) (d : ℕ) := if d+1 < c.skip then 0 else c.q

def physicalMiss (c : Code.Clock) (sites : ℕ → Code.Site) (v : ℕ → Fin 4 → ℕ)
    (m depth : ℕ) (d : Fin 4) : ℚ :=
  if c.tick d.val ≤ c.j then 1
  else ∏ i ∈ range m, (1-covered (sites i) (c.g d.val) (v i d) (chargeQ c d.val) depth)

theorem clock_miss {charges : ℕ} (plans : Code.Plans charges)
    (ha : Code.Plans.Audited plans) (c : Code.Clock)
    (sites : ℕ → Code.Site) (v : ℕ → Fin 4 → ℕ) (m depth : ℕ) (d : Fin 4)
    (hs : ∀ i < m, Admissible (sites i))
    (hv : ∀ i < m, c.j < c.tick d.val →
      Compatible (sites i).tc (sites i).G (c.g d.val) (v i d))
    (hj : c.column d.val < 26)
    (hc : chargeTest (chargeQ c d.val) (Code.field charges 96 (c.column d.val))) :
    (c.unpaid plans sites m d.val : ℚ) / 2^48 ≤ physicalMiss c sites v m depth d := by
  unfold Code.Clock.unpaid physicalMiss
  split
  · norm_num
  next h =>
    exact covered_product plans ha hj hc sites (fun i => v i d) depth m hs
      (fun i hi => hv i hi (Nat.lt_of_not_ge h))

#print axioms clock_miss
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
