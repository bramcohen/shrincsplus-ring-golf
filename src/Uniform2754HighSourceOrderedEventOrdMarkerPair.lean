import Uniform2754HighSourceOrderedEventOrdMarkerScalar

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker
variable (S : Res) (R : Schedule)

/-- The two coefficients are for no extra companion and one extra companion. -/
def single (i : ℕ) (j : ℕ) : ℚ := if j = i then 1 else 0

def column (i : ℕ) := count S R (single i) [0,1,2,3] .active 0

theorem pair_formula (f : ℕ → ℚ) (n : ℕ) (ds : List (Fin 4)) (s : State) :
    count S R f ds s n =
      count S R (single 0) ds s 0 * f n + count S R (single 1) ds s 0 * f (n+1) := by
  induction ds generalizing s with
  | nil => cases s <;> simp [count,single]
  | cons d ds ih =>
    cases s <;> simp only [count,tickCount,Rate.active,ih] <;> ring

theorem reduce_cons (f : ℕ → ℚ) (rs : List Schedule) (n : ℕ) :
    reduce S f (R::rs) n =
      column S R 0 * reduce S f rs n + column S R 1 * reduce S f rs (n+1) :=
  pair_formula S R (reduce S f rs) n [0,1,2,3] .active

#print axioms reduce_cons
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
