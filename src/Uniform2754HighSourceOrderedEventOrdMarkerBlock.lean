import Uniform2754HighSourceOrderedEventOrdMarkerFees
import Uniform2754HighSourceOrderedEventOrdMarkerPlan

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker

theorem Fees.apply_upper (a b : Fees) (ds : List (Fin 4)) (h : b.miss ≤ a.miss)
    {f g : Value} (hg : Good g) (he : f ≤ g) :
    a.applyDays f ds ≤ b.applyDays g ds := by
  induction ds with
  | nil => exact he
  | cons d ds ih => exact a.upper b d (h d) (b.apply_good ds hg) ih

structure Block where
  rates : List Schedule
  fees : Fees

namespace Block

def weight (B : Block) (f : Value) :=
  groupPrice (B.fees.applyDays f [0,1,2,3]) B.rates (fun _ => false) 0

structure Encloses (a b : Block) : Prop where
  rates : Groups a.rates b.rates
  unpaid : b.fees.miss ≤ a.fees.miss

theorem Encloses.upper {a b : Block} (h : a.Encloses b) {f g : Value}
    (hg : Good g) (he : f ≤ g) : a.weight f ≤ b.weight g :=
  group_upper (b.fees.apply_good _ hg) (a.fees.apply_upper _ _ h.unpaid hg he)
    h.rates _ _

theorem nonneg (a : Block) {f : Value} (hf : Good f) : 0 ≤ a.weight f :=
  (group_good (a.fees.apply_good _ hf) a.rates).nn _ _

#print axioms Encloses.upper
end Block
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
