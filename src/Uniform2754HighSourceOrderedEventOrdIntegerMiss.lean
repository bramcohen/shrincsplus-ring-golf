import Uniform2754HighSourceOrderedEventOrdIntegerFold
import Uniform2754HighSourceOrderedEventOrdMarkerMatrix

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers
open Marker

structure Miss (D : ℕ) where
  num : Fin 4 → ℕ
  cap : ∀ d, num d ≤ D

namespace Miss
variable {D : ℕ} (a : Miss D)

def fees (h : 0 < D) : Fees where
  miss := fun d => (a.num d : ℚ) / D
  nn := fun _ => by positivity
  le := by
    intro d
    rw [div_le_iff₀ (by positivity : (0:ℚ) < D),one_mul]
    exact_mod_cast a.cap d

def units (S : Res) (ds : List (Fin 4)) :=
  (ds.map fun d => if S d then a.num d else D).prod

theorem feeProduct_eq (h : 0 < D) (S : Res) (ds : List (Fin 4)) :
    Marker.feeProduct S (a.fees h) ds = (a.units S ds : ℚ) / (D:ℚ)^ds.length := by
  induction ds with
  | nil => simp [Marker.feeProduct,units]
  | cons d ds ih =>
    change (if S d then (a.fees h).miss d else 1) * Marker.feeProduct S (a.fees h) ds = _
    rw [ih,List.length_cons,pow_succ']
    have he : (if S d then (a.fees h).miss d else 1) =
        ((if S d then a.num d else D : ℕ):ℚ) / D := by
      cases hd : S d <;> simp [fees,div_self (by positivity : (D:ℚ) ≠ 0)]
    rw [he,div_mul_div_comm]
    simp only [units,List.map_cons,List.prod_cons,Nat.cast_mul]

#print axioms feeProduct_eq
end Miss
end Packed.Markers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
