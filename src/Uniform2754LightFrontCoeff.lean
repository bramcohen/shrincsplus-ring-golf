import Uniform2754LightGroupTriangle

/-! UNTESTED. A front coefficient depends on the final split only
through the one bit recording whether the back size exceeds twelve.
The expensive pairing sum does not read any back tickets. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Reuse WideFinal
open _root_.Uniform2754.LightCost (sumTo)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FeeArrays

def coefficientTerm (F : Side) (D x i r : ℕ) (wide side : Bool) :=
  if (decide (12 < r+x) || wide) = side then
    raiseTicket (D-x) r (F side (r+x) (r+i) * (r+i).choose r * (D-x).descFactorial r)
  else 0

def coefficient (F : Side) (D x i : ℕ) (wide side : Bool) :=
  loop (fun r => coefficientTerm F D x i r wide side) (D-x+1)

def pairedRead (q D j s x i : ℕ) (F G : Side) :=
  let e := D-x+s
  let wide := decide (12 < e)
  if j-i ≤ e then
    raiseTicket (2*q) (D+s+(D-x))
      (lanePay (coefficient F D x i wide false) (fun _ => G false e (j-i)) +
       lanePay (coefficient F D x i wide true) (fun _ => G true e (j-i)))
  else 0

theorem pairedRead_eq (q D j s x i : ℕ) (F G : Side) (hd : D+s ≤ q) :
    pairedRead q D j s x i F G =
      ∑ r ∈ range (D-x+1), raiseTicket (2*q) (D+s+r) (offsetCell D j s r x i F G) := by
  by_cases ok : j-i ≤ D-x+s
  · simp only [pairedRead, if_pos ok, lanePay_eq, coefficient, loopEq, raiseTicket, sum_mul,
      ← sum_add_distrib]
    refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    have ex : 2*q-(D+s+r) = (D-x-r)+(2*q-(D+s+(D-x))) := by omega
    have de : D-x+s-s = D-x := by omega
    by_cases left : 12 < r+x <;> by_cases right : 12 < D-x+s <;>
      simp [offsetCell, ok, rawEntry, coefficientTerm, raiseTicket, left, right, de, ex,
        pow_add] <;> ac_rfl
  · simp [pairedRead, offsetCell, ok, raiseTicket]

#print axioms pairedRead_eq
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
