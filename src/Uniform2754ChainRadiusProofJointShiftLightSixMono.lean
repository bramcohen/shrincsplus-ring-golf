import Uniform2754ChainRadiusProofJointShiftLightSixRun
/-!
UNTESTED (not built by the author).

Interface for lifting the counter route beyond load 6: `MonoRun` is the monotonicity hypothesis on the run cost, and
`taggedCount_of_extremal` reduces `TaggedCount` to the extremal windows.
No `sorry`.
-/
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

/-- UNTESTED.  Monotonicity of the run cost in the window: for windows with the same `k`, a window
that is componentwise larger in `(x, y, z, ty, tz)` costs at least as much. -/
def MonoRun (u b q : ℕ) (F : CountFee) : Prop :=
  ∀ (h : Bool) (w w' : Window), valid w q → valid w' q → w.tx = 0 → w'.tx = 0 →
    w.k = w'.k → w.x ≤ w'.x → w.y ≤ w'.y → w.z ≤ w'.z → w.ty ≤ w'.ty → w.tz ≤ w'.tz →
      countRun u b q F h w ≤ countRun u b q F h w'

/-- UNTESTED.  With `MonoRun`, `TaggedCount` follows from the extremal windows only: `k+x+y+z = q`
and the largest tags (`3` when the part is nonempty, `0` otherwise). -/
theorem taggedCount_of_extremal (u b q : ℕ) (F G : CountFee) (hm : MonoRun u b q F)
    (ext : ∀ (k x y z : Fin (q+1)), k.val+x.val+y.val+z.val = q → ∀ h : Bool,
      countRun u b q F h ⟨k,x,y,z,0,if y.val=0 then 0 else 3,if z.val=0 then 0 else 3⟩ ≤ G h k) :
    TaggedCount u b q F G := by
  intro k x y z hsum ty tz h hy hz
  have hty : ty.val ≤ 3 := Nat.lt_succ_iff.mp ty.isLt
  have htz : tz.val ≤ 3 := Nat.lt_succ_iff.mp tz.isLt
  obtain ⟨s, hs⟩ : ∃ s, s = q - (k.val+x.val+y.val+z.val) := ⟨_, rfl⟩
  have xs : x.val + s < q+1 := by omega
  have e := ext k ⟨x.val+s,xs⟩ y z (by dsimp only; omega) h
  refine le_trans (hm h ⟨k,x,y,z,0,ty,tz⟩ ⟨k,x.val+s,y,z,0,
    if y.val=0 then 0 else 3,if z.val=0 then 0 else 3⟩ ?_ ?_ rfl rfl rfl ?_ le_rfl le_rfl ?_ ?_) e
  · unfold valid; dsimp only; omega
  · unfold valid; dsimp only; omega
  · dsimp only; omega
  · dsimp only; by_cases h0 : y.val = 0
    · simp [h0, hy h0]
    · simp [h0]; omega
  · dsimp only; by_cases h0 : z.val = 0
    · simp [h0, hz h0]
    · simp [h0]; omega

#print axioms taggedCount_of_extremal
end Six
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
