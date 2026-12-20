import Uniform2754HighSourceOrderedEventOrdBillFour
import Uniform2754HighSourceOrderedEventOrdIntegerCount

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill
open Marker

def Path.get (v : Path) : State → ℕ
  | .active => v.active
  | .companion => v.companion
  | .spent => v.spent

variable {D : ℕ} (S : Res) (R : Days4 D) (r : ℕ)

def linear (ds : List (Fin 4)) (s : State) :=
  tally S R 0 ds s + tally S R 1 ds s * r

theorem linear_nil (s : State) :
    (Path.mk 1 r 1).get s = linear S R r [] s := by
  cases s <;> simp [Path.get,linear,tally]

theorem linear_step (d : Fin 4) (ds : List (Fin 4)) (hz : (R d).low = 0)
    {v : Path} (h : ∀ s, v.get s = linear S R r ds s) (s : State) :
    (step D (R d).resolve (R d).arrive (S d) v).get s =
      linear S R r (d::ds) s := by
  have ha : v.active = _ := h .active
  have hb : v.companion = _ := h .companion
  have hc : v.spent = _ := h .spent
  cases s <;> simp only [Path.get,step,ha,hb,hc,linear,tally,next,pass,Units.scale,hz,
    Nat.add_zero,Nat.sub_zero] <;> ring

#print axioms linear_step
end Packed.Markers.Bill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
