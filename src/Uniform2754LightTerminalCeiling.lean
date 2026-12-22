import Uniform2754T2Sources

/-! UNTESTED. `TerminalSource q L` from a bound on the terminal charge.  If `charge i q h w ≤ cap h w` on `domain q w`
and the digit limit covers `3999 * 2^144 * cap h w` against `rowUnit gridUnit q`, the terminal source holds.
Load four takes `cap h w = fourSeed h w.k` from the merged ceiling, the same shape as `terminalSource_three`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open scoped Classical
noncomputable section
namespace Sources

theorem terminalSource_of_charge_le (q : ℕ) (cap : Bool → Window → ℕ)
    (charge_le : ∀ (i : Fin 3) (h : Bool) (w : Window), domain q w → charge i q h w ≤ cap h w)
    (L : Bool → Window → ℕ)
    (hL : ∀ h w, domain q w → 3999 * 2^144 * cap h w ≤ L h w * rowUnit gridUnit q) :
    TerminalSource q L := by
  intro i h w hw
  exact (Nat.mul_le_mul_left (3999 * 2^144) (charge_le i h w hw)).trans (hL h w hw)

#print axioms terminalSource_of_charge_le
end Sources
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
