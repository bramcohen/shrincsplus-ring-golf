import Uniform2754LightWarmTerminal

/-! UNTESTED (never built; no toolchain). Allowance-parametric form of the 2,753 module `Uniform2754LightWarmTerminal`: the allowance
`117578906000` is the argument `A`; proofs are the amine ones; allowance-free defs come from the imported `Uniform2754LightWarmTerminal`. Original note: UNTESTED. Apply this to WarmTail.warmRetained now and
natural_terminal_of_rows. No grid price or width policy is required. -/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical (batchedTargets)
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

namespace BankLoad

theorem retained_of_warm_terminal_at (A : ℕ) {W T : ℚ} (hA : (A : ℚ) / 10^9 ≤ T)
    (warm : ∀ {E : LossDeck}, Due PhysicalSum.ChainRim.guide E →
      (∑ i : Fin 26, retainedAt i) ≤ W + dutyPrice E + 123/1000)
    {cap : Fin 28 → ℕ}
    (terminal : dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, cap t : ℕ) : ℚ) / 10^9)
    (room : (∑ t, cap t) ≤ A) :
    (∑ i : Fin 26, retainedAt i) ≤ W + T + 123/1000 := by
  have paid : dutyPrice (naturalDeck gridUnit) ≤ T := by
    refine terminal.trans ?_
    calc
      _ ≤ (A : ℚ) / 10^9 :=
        div_le_div_of_nonneg_right (by exact_mod_cast room) (by positivity)
      _ ≤ T := hA
  exact (warm (naturalChecked (R := gridUnit) (by decide))).trans
    (add_le_add (add_le_add le_rfl paid) le_rfl)

#print axioms retained_of_warm_terminal_at

open Lean
/-- `warmRetainedAt% hA terminal room`: as `warmRetained%` with the allowance `A` and the 2,752 totals `W` (warm) and `T` (terminal)
fixed by the types of the warm field and of `hA : (A : ℚ) / 10^9 ≤ T`. -/
macro "warmRetainedAt% " A:term:max hA:term:max terminal:term:max room:term:max : term => do
  let warm := mkIdent `Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.WarmTail.warmRetained
  let now := mkIdent `Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature.selected
  `(retained_of_warm_terminal_at (A := $A) (hA := $hA) (fun {E} due => $warm $now due) $terminal $room)
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

