import Uniform2754LightLoadPlan

/-! UNTESTED. Build the final comparison from independently checked load intervals. No proof needs to reduce the full range at once. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad


open _root_.Uniform2754.LightCost

def sliceCost (cap : ℕ → ℕ) (lo n : ℕ) :=
  _root_.Uniform2754.LightCost.sumTo (fun j => cap (lo+j)) n

theorem sliceCost_append (cap : ℕ → ℕ) (lo m n : ℕ) :
    sliceCost cap lo (m+n) = sliceCost cap lo m + sliceCost cap (lo+m) n := by
  unfold sliceCost
  induction n with
  | zero => simp [_root_.Uniform2754.LightCost.sumTo]
  | succ n ih =>
    have h1 : _root_.Uniform2754.LightCost.sumTo (fun j => cap (lo+j)) (m+(n+1)) =
        _root_.Uniform2754.LightCost.sumTo (fun j => cap (lo+j)) (m+n) + cap (lo+(m+n)) := rfl
    have h2 : _root_.Uniform2754.LightCost.sumTo (fun j => cap (lo+m+j)) (n+1) =
        _root_.Uniform2754.LightCost.sumTo (fun j => cap (lo+m+j)) n + cap (lo+m+n) := rfl
    rw [h1, h2, ih,
      Nat.add_assoc (_root_.Uniform2754.LightCost.sumTo (fun j => cap (lo+j)) m), Nat.add_assoc lo m n]

theorem sliceCost_join {cap : ℕ → ℕ} {lo m n a b : ℕ}
    (left : sliceCost cap lo m ≤ a) (right : sliceCost cap (lo+m) n ≤ b) :
    sliceCost cap lo (m+n) ≤ a+b := by
  rw [sliceCost_append]
  exact Nat.add_le_add left right

theorem loadPlanCheck_iff_slice (cap : ℕ → ℕ) :
    loadPlanCheck cap = true ↔ sliceCost cap 3 26 ≤ 117578906000 := by
  rw [loadPlanCheck, decide_eq_true_eq, show (26 : ℕ) = 1+25 by decide,
    sliceCost_append cap 3 1 25]
  have shift : (fun j : ℕ => cap (3+j+1)) = (fun j => cap (3+1+j)) := by
    funext j
    exact congrArg cap (by omega)
  rw [shift, show sliceCost cap 3 1 = cap 3 by simp [sliceCost, _root_.Uniform2754.LightCost.sumTo]]
  exact Iff.rfl

#print axioms sliceCost_join
#print axioms loadPlanCheck_iff_slice
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
