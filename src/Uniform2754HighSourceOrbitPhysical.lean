import Uniform2754HighSourceOrbit
import Uniform2754HighSourceExchange
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch Seat
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t : ℕ} (P : Prefix s f k t)
    (U : Fin 3 → Plan t) (T : (Fin 3 → Option Trace) → Prop)

def realSeat : Fin 3 → Seat := ![.A,.B,.C]
def booked (g : Fin 6) (x : Bucket 3) :=
  (∀ i,atStop P (realSeat (order g i)) (U i).stop (x (order g i))) ∧
  T (fun i => shown k (U i) (x (order g i)))

def bookedFee (g : Fin 6) := probability (booked P U T g)
def byOrder (g : Fin 6) := scaled P U T (realSeat (order g 0)) (realSeat (order g 1)) (realSeat (order g 2))

theorem actualSeats : sumSeats P U T = ∑ g,byOrder P U T g := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,←add_assoc]
  rfl

theorem actualOrder (g : Fin 6) :
    byOrder P U T g = (∏ i,aux (U i).stop) * bookedFee P U T g := by
  let v := fun i => realSeat (order g i)
  have e : ![v 0,v 1,v 2] = v := by funext i;fin_cases i <;> rfl
  change scaled P U T (v 0) (v 1) (v 2) = _
  unfold scaled bookedFee probability avg
  simp only [e]
  rw [←Equiv.sum_comp (shiftBucket (shuffle g))]
  rfl
#print axioms actualSeats
#print axioms actualOrder
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
