import Uniform2754LightFeeArrays

/-! UNTESTED. Advancing one cold step saves seven times a shorter
sleep column. These savings decrease, including across saturation. -/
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

theorem sleep_step (f : ℕ → ℕ) (n k j : ℕ) (hk : k ≤ n) :
    sleepy f (n+1) (k+1) j = sleepy f (n+1) k j + 7 * sleepy f n k (j+1) := by
  induction k generalizing n j with
  | zero =>
    rw [sleepy, sleepy]
    simp only [Nat.succ_sub_one, Nat.zero_sub, Nat.succ_ne_zero, if_false, if_true]
    omega
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have a := ih n j (by omega)
      have b := ih n (j+1) (by omega)
      simp only [sleepy, Nat.succ_sub_one, Nat.succ_ne_zero, if_false] at a b ⊢
      omega

def saving (f : ℕ → ℕ) (n j gap : ℕ) :=
  if gap < n then 7 * sleepy f (n-1) (n-1-gap) (j+1) else 0

theorem sleep_drop (f : ℕ → ℕ) (n j gap : ℕ) :
    sleepy f n (n-gap) j = sleepy f n (n-(gap+1)) j + saving f n j gap := by
  unfold saving
  split
  · cases n with
    | zero => omega
    | succ n =>
      rw [show n+1-gap=n-gap+1 by omega, show n+1-(gap+1)=n-gap by omega,
        Nat.succ_sub_one]
      exact sleep_step f n (n-gap) j (Nat.sub_le _ _)
  · rw [show n-gap=0 by omega, show n-(gap+1)=0 by omega, add_zero]

theorem saving_anti (f : ℕ → ℕ) (n j : ℕ) : Antitone (saving f n j) := by
  intro g h gh
  unfold saving
  split_ifs
  · exact Nat.mul_le_mul_left _ (sleep_mono _ _ (Nat.sub_le_sub_left gh _) _)
  all_goals omega

#print axioms sleep_drop
#print axioms saving_anti
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
