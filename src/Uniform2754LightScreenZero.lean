import Uniform2754LightScreenEntry
import Uniform2754LightScreenFinite

/-! UNTESTED. No recorded entry: the stake and its refreshed average are zero.

If the snapshot has no entry (`x.2.2 = none`), every expense is zero (`expenseAt_none`), so the stake is zero (`stake_none`) and so is its average over the new starts at the refreshed key
(`refreshed_stake_none`; `refreshed` keeps the second component of the snapshot). This is an equality of numbers only: it does not say that a `Charged` statement holds at amount zero, and no
existing `Charged` at zero for an arbitrary adversary was found in the public files. -/
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Final Alias29.Contest
open _root_.Alias29.Digest (Answer)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 3600
set_option exponentiation.threshold 10000

variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
variable (dec : Snapshot D → BitVec 256 → Option Answer)
variable (a : Player) (Q : Nat) (loss : Pay D)

/-- UNTESTED. With no entry the stake is zero. -/
theorem stake_none (x : Snapshot D × Side) (h : x.1.2.2 = none) :
    stake sites roots cb dec a Q loss x = 0 := by
  unfold stake
  have e : (fun T => expense sites roots cb a Q x.1 x.2.1 T loss x.2.2) = fun _ => (0 : ℝ≥0∞) := by
    funext T
    unfold expense
    rw [h]
    rfl
  rw [e]
  exact expectedValue_const (by simp) _

/-- UNTESTED. With no entry the refreshed average of the stake is zero. -/
theorem refreshed_stake_none (ok : Salted.Contains D) (x : Snapshot D) (s : Side) (h : x.2.2 = none) :
    expectedValue (startTable Message)
      (fun r => stake sites roots cb dec a Q loss (Salted.refreshed ok x r,s)) = 0 := by
  have e : (fun r => stake sites roots cb dec a Q loss (Salted.refreshed ok x r,s)) = fun _ => (0 : ℝ≥0∞) :=
    funext fun r => stake_none sites roots cb dec a Q loss _ h
  rw [e]
  exact expectedValue_const (by simp) _

#print axioms stake_none
#print axioms refreshed_stake_none
end
end Alias29.Shortage.Replay
