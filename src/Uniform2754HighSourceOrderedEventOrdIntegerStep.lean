import Uniform2754HighSourceOrderedEventOrdIntegerRates

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers
open Marker
variable {D : ℕ} (S : Res)

def pass (d : Fin 4) : ℕ := if S d then 0 else 1

def next (d : Fin 4) (r : Units D) (x : State → ℕ) : State → ℕ
  | .active => 2 * ((D-(r.resolve+r.low))*x .active +
      r.resolve * pass S d * x .active + r.arrive * x .companion)
  | .companion => r.scale * pass S d * (x .companion + x .spent)
  | .spent => 2 * r.scale * x .spent

theorem pass_eq (d : Fin 4) : allowBit S d true = (pass S d : ℚ) := by
  cases h : S d <;> simp [pass,allowBit,h]

theorem next_eq (h : 0 < D) (d : Fin 4) (r : Units D)
    (v : Scalar) (x : State → ℕ) (Z : ℕ)
    (he : ∀ s, v s 0 = (x s : ℚ)/Z) (s : State) :
    Marker.tickCount S d (r.rate h) v s 0 = (next S d r x s : ℚ) / (2 * D * Z) := by
  cases s <;> simp only [Marker.tickCount,Rate.active,Units.stay_eq,Units.scale_eq,pass_eq,he,next,
    Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,div_eq_mul_inv,mul_inv_rev]
  · simp only [Units.rate]
    ring
  · ring
  ring

#print axioms next_eq
end Packed.Markers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
