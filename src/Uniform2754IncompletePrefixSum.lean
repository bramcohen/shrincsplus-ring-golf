import Uniform2754IncompletePrefixCharge
import Uniform2754IncompletePrefixBundle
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

open OrbitLimits
namespace Stem
variable {u : Stem q} {h : ℕ}

def columns (p : Fin q → Spot → ℚ) (s : Finset Spot) : ℚ :=
  ∑ a : ↥s ↪ Fin q, ∏ z, p (a z) z.val

def Tilt.bill {g : ℤ} (v : Tilt q t h g) (R : Roots) (p : Fin q → Spot → ℚ) (r : ℕ) : ℚ :=
  ∑ s ∈ (slotsHere g h).powerset, (v.pay s : ℚ) * columns p s * spotMarks R s r

theorem Rates.total {p : Fin q → Spot → ℚ} (rate : u.Rates k t (slotsHere u.g h) p)
    (v : Tilt q t h u.g) (R : Roots) {r : ℕ} (zero : 0 < r → labelPrice R r 0 = 0) :
    ∑ i, (u.offer v i).mass k t * marksAt R (u.offer v i).D r ≤
      u.mass * v.bill R p r := by
  rw [Fintype.sum_sigma,Tilt.bill,mul_sum,←Finset.sum_attach (slotsHere u.g h).powerset]
  refine sum_le_sum fun s _ => ?_
  have sub := mem_powerset.mp s.property
  have rs : u.Rates k t s.val p := fun i z hz => rate i z (sub hz)
  rw [columns,mul_sum,sum_mul,mul_sum]
  exact sum_le_sum fun a _ => rs.charge a _ R zero

#print axioms Rates.total
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
