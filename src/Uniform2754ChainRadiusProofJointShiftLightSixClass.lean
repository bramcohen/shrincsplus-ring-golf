import Uniform2754ChainRadiusProofJointShiftLightSixRun
/-!
UNTESTED (not built by the author).

First step of splitting the stage-0 counter fee by the class of the successor window (all-cold high-y tail or not):
a class-resolved fee and dot product, and the comparison with the scalar fee. No sorry.
-/
import Uniform2754ChainRadiusProofJointShiftLightCache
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
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later


namespace Six

/-- UNTESTED.  A class-resolved fee: the next-stage fee of a successor of population `s` with the all-cold tail flag
`c` (`c = true`: the successor window is the all-cold high-`y` tail).  The scalar `CountFee` is the case where the fee
does not depend on `c`. -/
abbrev ClassFee := Bool → ℕ → Bool → ℕ

/-- The class-resolved dot product: `rc a c s` is the part of the line coefficient of population `s`, age flag `a`,
whose successor has class `c`. -/
def dotC (rc : Bool → Bool → ℕ → ℕ) (F : ClassFee) (k n : ℕ) : ℕ :=
  sumTo (fun s => ∑ a : Bool, ∑ c : Bool, rc a c s * F a s c) (k+n+1)

/-- If the class parts add up to the scalar coefficient and the class fee never exceeds the scalar fee `G`, the
class-resolved dot product is at most the scalar one.  So every scalar-fee statement is the special case, and
splitting only the high-`y` tail below `G` can only lower the bound. -/
theorem dotC_le (rc : Bool → Bool → ℕ → ℕ) (rate : Bool → ℕ → ℕ) (F : ClassFee) (G : CountFee) (k n : ℕ)
    (hsplit : ∀ a s, rc a true s + rc a false s = rate a s)
    (hF : ∀ a s c, F a s c ≤ G a s) :
    dotC rc F k n ≤ sumTo (fun s => rate true s * G true s + rate false s * G false s) (k+n+1) := by
  unfold dotC
  rw [sumTo_eq, sumTo_eq]
  refine sum_le_sum fun s _ => ?_
  have key : ∀ a : Bool, rc a true s * F a s true + rc a false s * F a s false ≤ rate a s * G a s := by
    intro a
    calc rc a true s * F a s true + rc a false s * F a s false
        ≤ rc a true s * G a s + rc a false s * G a s :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (hF a s true)) (Nat.mul_le_mul_left _ (hF a s false))
      _ = rate a s * G a s := by rw [← hsplit a s]; ring
  simp only [Fintype.sum_bool]
  exact Nat.add_le_add (key true) (key false)

/-- The scalar case: a fee that does not depend on the class gives equality. -/
theorem dotC_scalar (rc : Bool → Bool → ℕ → ℕ) (rate : Bool → ℕ → ℕ) (G : CountFee) (k n : ℕ)
    (hsplit : ∀ a s, rc a true s + rc a false s = rate a s) :
    dotC rc (fun a s _ => G a s) k n = sumTo (fun s => rate true s * G true s + rate false s * G false s) (k+n+1) := by
  unfold dotC
  rw [sumTo_eq, sumTo_eq]
  refine sum_congr rfl fun s _ => ?_
  simp only [Fintype.sum_bool]
  have h1 := hsplit true s
  have h2 := hsplit false s
  rw [← h1, ← h2]
  ring

#print axioms dotC_le
#print axioms dotC_scalar
end Six
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
