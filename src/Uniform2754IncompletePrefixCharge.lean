import Uniform2754IncompletePrefixPrice
import Uniform2754IncompletePrefixMarks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits OrbitLimits.Suffix
namespace Stem
variable {u : Stem q} {s : Finset Spot}

def mass (u : Stem q) : ℚ :=
  probability u.Q * probability (Uniform2754.HighSource.history u.H)

theorem Rates.charge {p : Fin q → Spot → ℚ} (rate : u.Rates k t s p)
    (a : ↥s ↪ Fin q) (w : ℚ≥0) (R : Roots) {r : ℕ}
    (zero : 0 < r → labelPrice R r 0 = 0) :
    (u.box a w).mass k t * marksAt R (u.box a w).D r ≤
      u.mass * ((w : ℚ) * (∏ z, p (a z) z.val) * spotMarks R s r) := by
  have nn : 0 ≤ spotMarks R s r := by
    unfold spotMarks
    exact sum_nonneg fun _ _ => prod_nonneg fun _ _ => by unfold labelPrice; positivity
  change (w : ℚ) * probability u.Q * probability ((u.box a w).helpers k t) *
    marksAt R (OrbitLimits.Suffix.schedule a) r ≤ _
  rw [markSchedule R a zero]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rate.helpers a w)
    (mul_nonneg (by positivity) (probNN _))) nn).trans ?_
  unfold mass
  exact le_of_eq (by ring)

#print axioms Rates.charge
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
