import Uniform2754HighSourceOrderedEventOrdWindowData

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker

/-- An exact marker uses low = arrive. For a group, low and arrive are
the two endpoints of the interval of arrival probabilities. -/
structure Rate where
  resolve : ℚ
  arrive : ℚ
  low : ℚ
  resolve_nn : 0 ≤ resolve
  low_nn : 0 ≤ low
  ordered : low ≤ arrive
  budget : resolve + low ≤ 1

namespace Rate
variable (r s : Rate)

def scale := 1 + (r.arrive - r.low)

def Encloses := r.resolve ≤ s.resolve ∧ r.arrive ≤ s.arrive ∧ s.low ≤ r.low

def active (stay pay join : ℚ) :=
  (1-r.resolve-r.low)*stay + r.resolve*pay + r.arrive*join

theorem scale_ge : 1 ≤ r.scale := le_add_of_nonneg_right (sub_nonneg.mpr r.ordered)

theorem stay_nn : 0 ≤ 1-r.resolve-r.low :=
  sub_nonneg.mpr (le_sub_iff_add_le.mpr ((add_comm _ _).trans_le r.budget))

theorem arrive_nn : 0 ≤ r.arrive := r.low_nn.trans r.ordered

theorem active_mono {a b c x y z : ℚ} (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ z) :
    r.active a b c ≤ r.active x y z :=
  add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha r.stay_nn)
    (mul_le_mul_of_nonneg_left hb r.resolve_nn)) (mul_le_mul_of_nonneg_left hc r.arrive_nn)

theorem active_nn {a b c : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ r.active a b c := by
  simpa [active] using r.active_mono ha hb hc

#print axioms active_mono
end Rate
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
