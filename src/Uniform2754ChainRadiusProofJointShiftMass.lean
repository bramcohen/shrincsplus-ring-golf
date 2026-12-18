import Uniform2754ChainRadiusProofJointShiftStream
import Uniform2754ChainRadiusProofJointShiftLinkWild
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)


namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)

def fullMax (q : ℕ) (E : Evt) : MaxEvt := fun b l =>
  ∑ s ∈ allMarked q, if s.base.lit = l then E b s else 0

theorem fullPos (q : ℕ) (E : Evt) (ep : ∀ b s,0 ≤ E b s)
    (b : Fin 11) (l : ℕ) : 0 ≤ fullMax q E b l := by
  exact sum_nonneg fun s _ => by split;exact ep _ _;exact le_rfl

theorem fullLe (q : ℕ) (E : Evt) (ep : ∀ b s,0 ≤ E b s)
    (b : Fin 11) (s : Marked) (hs : Sound s q) : E b s ≤ fullMax q E b s.base.lit := by
  unfold fullMax
  have m := (memUniverse s q).mpr hs
  have e := single_le_sum (f:=fun v : Marked => if v.base.lit = s.base.lit then E b v else 0)
    (fun v _ => by split;exact ep _ _;exact le_rfl) m
  simpa only [if_true] using e

def prescribed (D : Books) (u q e t j : ℕ) (s : Marked) :=
  let z := binding D u q e t
  weight (z.state j) s + z.old j s.base.lit

theorem combinedRow (D : Books) (u q e t j : ℕ) (E : Evt) (b : Fin 11) :
    replayAt D u q e t j (instant E (fullMax q E) b) =
      ∑ s ∈ allMarked q, (prescribed D u q e t j s:ℚ)/↑((2:ℕ)^192) * E b s := by
  simp only [replayAt,Pi.add_apply,rowMass,wild,instant,fullMax,mul_sum,prescribed,Nat.cast_add,
    add_div,add_mul,sum_add_distrib]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  have h := (memUniverse s q).mp hs
  have hx : s.base.lit ∈ range (q+1) := by
    simp only [Sound,Counts.size] at h
    rw [mem_range]
    omega
  simp [mul_ite,sum_ite_eq,hx]

#print axioms combinedRow
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
