import Uniform2754ChainLateProofDpCharge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n : ℕ}
open CensusDp

variable (j t : ℕ) (rate : ℕ → ℕ → Bool → ℚ) (h : Hist) (i m : ℕ)
    (f : Output → ℚ) (C used : Finset (Fin n)) (c : Bool)

theorem Action.rate_nn (nn : ∀ u d v, 0 ≤ rate u d v) (act : Action n) :
    0 ≤ act.actionRate j t rate h C used c := by
  cases act with
  | idle => exact zero_le_one
  | single l b hit =>
    rw [actionRate]
    refine mul_nonneg (div_nonneg (nn _ _ _) (by norm_num)) ?_
    unfold directMultiplier
    split_ifs <;> norm_num
  | duo q => exact mul_nonneg (nn _ _ _) (nn _ _ _)

theorem Action.charge_nn (nn : ∀ u d v, 0 ≤ rate u d v) (pos : ∀ o, 0 ≤ f o)
    (act : Action n) : 0 ≤ act.charge j t rate h i m f C used c :=
  mul_nonneg (act.rate_nn _ _ _ _ _ _ _ nn) (pos _)

#print axioms Action.charge_nn
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
