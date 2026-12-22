import Uniform2754LightTerminalCeiling

/-! UNTESTED. `TerminalSource q` from a per-count seed bound, with the digit limit rounded up from the seed:
`L h w = 3999 * 2^144 * seed h w.k / rowUnit gridUnit q + 1`.  Needs only `charge i q h w ≤ seed h w.k`, so it serves
every load whose merged ceiling is a count-indexed constant, without writing the limits out.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
namespace Sources

def seedLimit (q : ℕ) (seed : Bool → ℕ → ℕ) (h : Bool) (w : Window) : ℕ :=
  3999 * 2^144 * seed h w.k / rowUnit gridUnit q + 1

theorem terminalSource_of_seed (q : ℕ) (seed : Bool → ℕ → ℕ)
    (charge_le : ∀ (i : Fin 3) (h : Bool) (w : Window), domain q w → charge i q h w ≤ seed h w.k) :
    TerminalSource q (seedLimit q seed) :=
  terminalSource_of_charge_le q (fun h w => seed h w.k) charge_le _ (fun h w _ => by
    have hU : 0 < rowUnit gridUnit q := by
      unfold rowUnit gridUnit
      positivity
    have := (Nat.lt_mul_div_succ (3999 * 2^144 * seed h w.k) hU).le
    unfold seedLimit
    rwa [Nat.mul_comm (rowUnit gridUnit q)] at this)

#print axioms terminalSource_of_seed
end Sources
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
