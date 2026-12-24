import Uniform2754LightThreeComputed

/-! UNTESTED. A fixed reference bill for comparison with stored candidates. Its size against the remaining allowance is a separate check. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def threeFlat : Fin 3 → ℕ → Menu := fun _ _ _ _ => S

def threeBaseline : ThreeChainData threeFlat :=
  threeComputedData threeFlat (fun _ _ _ _ => rfl)

def threeBaselineRow (b : ℕ) (i : Fin 3) :=
  chainRowBound threeFlat threeBaseline.r
    (fun a => leastUnit
      (ticketRoot (Event.width a) 3 (rootMenu ((three threeFlat).base a 6) (threeBaseline.hits a)),
        (Event.width a)^3 * advanceUnit (Event.width a) 0 3 (H 3)) (billWeight 2 a.val) (stagePair 0))
    (fun a => leastUnit (threeRatioSix threeFlat a) (billWeight 2 a.val) (stagePair 6))
    b i

def threeBaselineTotal :=
  ((List.range 24).map fun j => threeBaselineRow (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum

def threeBaselineCap := (threeBaselineTotal + 10^6 - 1) / 10^6

theorem ceil_cap (n : ℕ) : n ≤ (n + 10^6 - 1) / 10^6 * 10^6 :=
  ceil_mul_ge n (10^6) (by norm_num)

theorem ceil_cap_of (n c : ℕ) (h : c = (n + 10^6 - 1) / 10^6) : n ≤ c * 10^6 :=
  h ▸ ceil_cap n

attribute [local irreducible] threeBaselineRow threeBaselineTotal

theorem threeBaseline_ceil : threeBaselineTotal ≤ threeBaselineCap * 10^6 :=
  ceil_cap_of threeBaselineTotal threeBaselineCap (by unfold threeBaselineCap; rfl)

theorem threeBaseline_paid : BankLoad.LocalBudget 2 threeBaselineCap := by
  refine three_localBudget_of_data threeFlat (fun _ _ _ _ => rfl) threeBaseline threeBaselineCap ?_
  exact threeBaseline_ceil

#print axioms threeBaseline_paid
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
