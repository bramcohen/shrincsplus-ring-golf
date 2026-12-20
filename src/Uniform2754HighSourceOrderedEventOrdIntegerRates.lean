import Uniform2754HighSourceOrderedEventOrdMarkerScalar

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers
open Marker

structure Units (D : ℕ) where
  resolve : ℕ
  arrive : ℕ
  low : ℕ
  ordered : low ≤ arrive
  budget : resolve + low ≤ D

namespace Units
variable {D : ℕ} (r : Units D)

def scale := D + (r.arrive-r.low)

def rate (h : 0 < D) : Rate where
  resolve := r.resolve / (D:ℚ)
  arrive := r.arrive / (D:ℚ)
  low := r.low / (D:ℚ)
  resolve_nn := by positivity
  low_nn := by positivity
  ordered := div_le_div_of_nonneg_right (by exact_mod_cast r.ordered) (by positivity)
  budget := by
    rw [←add_div,div_le_iff₀ (by positivity : (0:ℚ) < D),one_mul]
    exact_mod_cast r.budget

theorem scale_eq (h : 0 < D) :
    (r.rate h).scale = (r.scale:ℚ)/D := by
  rw [Rate.scale,scale,Nat.cast_add,Nat.cast_sub r.ordered,add_div,sub_div,
    div_self (by positivity : (D:ℚ) ≠ 0)]
  rfl

theorem stay_eq (h : 0 < D) :
    1-(r.rate h).resolve-(r.rate h).low = ((D-(r.resolve+r.low):ℕ):ℚ)/D := by
  rw [Nat.cast_sub r.budget,Nat.cast_add,sub_div,add_div,div_self (by positivity : (D:ℚ) ≠ 0)]
  simp only [rate]
  ring

#print axioms stay_eq
end Units
end Packed.Markers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
