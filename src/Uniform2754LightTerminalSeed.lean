import Uniform2754LightTerminalCeiling
import Uniform2754LightFirstSeed

/-! UNTESTED. `TerminalSource q` from a per-count seed bound, with the digit limit the least rounded-up cover
`firstSeedLimit q (3999 * seed h w.k)` of `3999 * 2^144 * seed` against `rowUnit gridUnit q`.  It is exactly zero for a
zero seed.  Needs only `charge i q h w ≤ seed h w.k`, so it serves every load whose merged ceiling is a count-indexed
constant, without writing the limits out.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
namespace Sources

def seedLimit (q : ℕ) (seed : Bool → ℕ → ℕ) (h : Bool) (w : Window) : ℕ :=
  firstSeedLimit q (3999 * seed h w.k)

theorem terminalSource_of_seed (q : ℕ) (seed : Bool → ℕ → ℕ)
    (charge_le : ∀ (i : Fin 3) (h : Bool) (w : Window), domain q w → charge i q h w ≤ seed h w.k) :
    TerminalSource q (seedLimit q seed) :=
  terminalSource_of_charge_le q (fun h w => seed h w.k) charge_le _ (fun h w _ => by
    have := (firstSeedLimit_le q (3999 * seed h w.k) (seedLimit q seed h w)).mp le_rfl
    calc 3999 * 2^144 * seed h w.k = 2^144 * (3999 * seed h w.k) := by ring
      _ ≤ seedLimit q seed h w * rowUnit gridUnit q := this)

theorem seedLimit_zero (q : ℕ) (seed : Bool → ℕ → ℕ) (h : Bool) (w : Window)
    (z : seed h w.k = 0) : seedLimit q seed h w = 0 := by
  unfold seedLimit
  rw [z, Nat.mul_zero]
  exact firstSeedLimit_zero q

#print axioms terminalSource_of_seed
#print axioms seedLimit_zero
end Sources
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
