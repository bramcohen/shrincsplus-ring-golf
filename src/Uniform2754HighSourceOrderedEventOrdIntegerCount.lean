import Uniform2754HighSourceOrderedEventOrdIntegerStep
import Uniform2754HighSourceOrderedEventOrdMarkerPair

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers
open Marker
variable {D : ℕ} (S : Res)

abbrev Days4 (D : ℕ) := Fin 4 → Units D

def schedule (h : 0 < D) (R : Days4 D) : Schedule := fun d => (R d).rate h

def tally (R : Days4 D) (i : ℕ) : List (Fin 4) → State → ℕ
  | [], s => if (match s with | .companion => 1 | _ => 0) = i then 1 else 0
  | d :: ds, s => next S d (R d) (tally R i ds) s

theorem tally_eq (h : 0 < D) (R : Days4 D) (i : ℕ) (ds : List (Fin 4)) (s : State) :
    count S (schedule h R) (single i) ds s 0 =
      (tally S R i ds s : ℚ) / ((2*D:ℕ) : ℚ)^ds.length := by
  induction ds generalizing s with
  | nil => cases s <;> simp [count,single,tally]
  | cons d ds ih =>
    have hh (a : State) := ih a
    rw [count,tally,List.length_cons,pow_succ',schedule]
    have e := next_eq S h d (R d) (count S (schedule h R) (single i) ds)
      (tally S R i ds) ((2*D)^ds.length)
      (by intro a; rw [Nat.cast_pow]; exact hh a) s
    simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using e

def point (R : Days4 D) (i : ℕ) := tally S R i [0,1,2,3] .active

theorem point_eq (h : 0 < D) (R : Days4 D) (i : ℕ) :
    Marker.column S (schedule h R) i = (point S R i : ℚ) / ((2*D:ℕ) : ℚ)^4 :=
  tally_eq S h R i [0,1,2,3] .active

#print axioms point_eq
end Packed.Markers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
