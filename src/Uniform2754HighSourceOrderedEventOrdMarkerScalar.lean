import Uniform2754HighSourceOrderedEventOrdMarkerGroup
import Uniform2754HighSourceOrderedEventOrdMarkerMask

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker

abbrev Scalar := State → ℕ → ℚ
variable (S : Res)

def tickCount (d : Fin 4) (r : Rate) (p : Scalar) : Scalar
  | .active, n => r.active (p .active n) (allowBit S d true * p .active n) (p .companion n)
  | .companion, n => r.scale * (allowBit S d true * (p .companion n + p .spent n)/2)
  | .spent, n => r.scale * p .spent n

def count (R : Schedule) (f : ℕ → ℚ) : List (Fin 4) → Scalar
  | [] => fun s n => match s with
    | .companion => f (n+1)
    | _ => f n
  | d :: ds => tickCount S d (R d) (count R f ds)

theorem roll_basis (R : Schedule) (f : ℕ → ℚ) (ds : List (Fin 4)) (s : State) :
    roll R (basis S f) ds s = basis S (count S R f ds s) := by
  induction ds generalizing s with
  | nil => cases s <;> rfl
  | cons d ds ih =>
    funext x n
    cases s <;> simp only [roll,count,tick,tickCount,ih,basis,through_move,Rate.active] <;> ring

def reduce (f : ℕ → ℚ) : List Schedule → ℕ → ℚ
  | [] => f
  | R :: rs => count S R (reduce f rs) [0,1,2,3] .active

theorem reduce_basis (f : ℕ → ℚ) (rs : List Schedule) :
    groupPrice (basis S f) rs = basis S (reduce S f rs) := by
  induction rs with
  | nil => rfl
  | cons R rs ih => rw [groupPrice,ih,roll_basis,reduce]

#print axioms reduce_basis
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
