import Uniform2754LightGroupLift

/-! UNTESTED. The initial side uses sizes at most D. The final side
uses sizes from s to D+s. Small-table accesses stop at twelve. -/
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

def Covers (F F' : Side) (lo hi : ℕ) : Prop :=
  ∀ big a h, lo ≤ a → a ≤ hi → h ≤ a → (big = false → a ≤ 12) →
    F big a h = F' big a h

theorem contraction_congr (q D j s : ℕ) (F G F' G' : Side)
    (hF : Covers F F' 0 D) (hG : Covers G G' s (D+s)) :
    contraction q D j s F G = contraction q D j s F' G' := by
  simp only [contraction, loopEq]
  refine sum_congr rfl fun r _ => ?_
  apply congrArg (raiseTicket (2*q) (D+s+r))
  simp only [rawDot, loopEq]
  refine sum_congr rfl fun a ha => sum_congr rfl fun h hh => ?_
  rw [mem_range] at ha hh
  split
  · rename_i ok
    let e := D-a+s+r
    let big := decide (12 < a ∨ 12 < e)
    have small : big = false → a ≤ 12 ∧ e ≤ 12 := by
      simp [big]
    have left := hF big a h (Nat.zero_le _) (by omega) (by omega) (fun b => (small b).1)
    have right := hG big e (j-(h-r)) (by unfold e; omega) (by unfold e; omega)
      ok.2 (fun b => (small b).2)
    exact congrArg₂ Nat.mul (congrArg (fun z => z * h.choose r) left)
      (congrArg (fun z => z * (e-s).descFactorial r) right)
  · rfl

#print axioms contraction_congr
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
