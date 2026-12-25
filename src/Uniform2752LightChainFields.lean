import Uniform2754LightThreeComputed
import Uniform2752LightThreeCap
import Uniform2754LightLeastHits

/-! UNTESTED. Extract the five stored tag menus directly from a valid chain. Its stages prove all the inner row checks, and folded root hits supply the final caps. -/
set_option autoImplicit false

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
namespace FittedLoad


namespace ThreeChainData
variable {p : Fin 3 → ℕ → Menu}

def tagFields (D : ThreeChainData p) (i : Fin 3) (m : ℕ) : Menu :=
  fun g a => D.r i (m+1) g (4+a)

theorem stored_eq (D : ThreeChainData p) (i : Fin 3) (m : ℕ) (hm : m ≤ 6) :
    threeStored p D.tagFields i m = D.r i m := by
  cases m with
  | zero => exact (D.zero i).symm
  | succ n =>
    funext g j
    rw [threeStored, if_neg (Nat.succ_ne_zero n)]
    by_cases h : j < 4
    · rw [if_pos h]
      exact (D.same i _ hm g j h).symm
    · rw [if_neg h, tagFields, show 4+(j-4) = j by omega] <;> rfl

def rootFields (D : ThreeChainData p) (i : Fin 3) :=
  FitMenu.leastHits (Event.width i) 3 ((three p).base i 6) (D.r i 5)

theorem stored_checks (D : ThreeChainData p) (neutral : ∀ i g, ∀ j < 4, p i 0 g j = S) :
    StoredChecks p D.tagFields D.rootFields := by
  refine ⟨neutral, ?_, ?_, ?_⟩
  · intro i
    rw [D.stored_eq i 1 (by decide)]
    exact D.rowsSix i
  · intro i m lo hi
    rw [D.stored_eq i (m+1) (by omega), D.stored_eq i m (by omega)]
    apply windowSlice_iff.mpr
    intro w hw
    unfold threeInnerRow
    apply decide_eq_true
    intro h
    rw [FitMenu.sparsePass_stage, FitMenu.stageCost_eq]
    exact D.inner i m lo (by omega) h w hw
  · intro i
    rw [D.stored_eq i 5 (by decide)]
    exact FitMenu.leastHits_ok _ _ _ _

#print axioms stored_checks
end ThreeChainData
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
