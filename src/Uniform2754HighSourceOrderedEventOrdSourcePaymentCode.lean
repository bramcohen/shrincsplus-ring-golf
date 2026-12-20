import Uniform2754HighSourceOrderedEventOrdSourceRates
import Uniform2754HighSourceOrderedEventOrdSourceLate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem test_iff (a : Code.Site) (g k : ℕ) (b : Bool) :
    a.test g k b = true ↔ allowed a.tc a.G g a.x (2^k) b := by
  by_cases h : g < a.G <;>
    simp [Code.Site.test,allowed,possible,lowParent,highParent,residue,covers,h,
      targetDelta,knownBit]

theorem units_eq (a : Code.Site) (g : ℕ) (hl : a.age ≤ g) (hu : g ≤ a.age+10)
    (b : Bool) :
    a.units g b = payment a.tc a.G g a.x (g-a.age) b := by
  simp only [Code.Site.units,hl,show g-a.age ≤ 10 by omega,true_and,ite_true,payment]
  split
  next h => rw [if_pos ((test_iff ..).mp h)]
  next h => rw [if_neg (mt (test_iff ..).mpr h)]

theorem payment_le_rate (a : Code.Site) (g : ℕ) (hl : a.age ≤ g) (hu : g ≤ a.age+10)
    (free b : Bool) :
    payment a.tc a.G g a.x (g-a.age) b ≤ a.rate g free b := by
  rw [← units_eq a g hl hu b]
  unfold Code.Site.rate
  rw [if_neg (not_lt.mpr hu)]
  split
  · exact le_max_right _ _
  exact le_rfl

#print axioms payment_le_rate
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
