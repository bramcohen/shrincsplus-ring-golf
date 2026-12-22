import Uniform2754T2Sources
import Uniform2754ChainRadiusProofJointShiftLightInvoice

/-! UNTESTED. `TerminalSource q L` from any load-`q` ceiling.  If `cap` bounds each digit `fast 5 gridUnit i q d h false w`
(`Billed cap q`) and each ceiling is below a seed `seed h w` on `domain q w`, then the terminal charge is at most
`4 * seed h w`, so a digit limit `L` covering `3999 * 2^144 * (4 * seed h w)` against `rowUnit gridUnit q` is a source.
This is the load-generic form of `terminalSource_three`; load four supplies its own ceiling and seed. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open scoped Classical
noncomputable section
namespace Sources

theorem charge_le_of_billed (q : ℕ) (cap : Charge) (seed : Bool → Window → ℕ)
    (billed : Billed cap q)
    (below : ∀ (i : Fin 3) (d : Fin 4) (h : Bool) (w : Window), domain q w →
      cap i d h false w ≤ seed h w)
    (i : Fin 3) (h : Bool) (w : Window) (hw : domain q w) :
    charge i q h w ≤ 4 * seed h w := by
  have e : charge i q h w = ∑ d : Fin 4, fast 5 gridUnit i q d h false w := rfl
  rw [e]
  calc ∑ d : Fin 4, fast 5 gridUnit i q d h false w ≤ ∑ d : Fin 4, seed h w :=
        sum_le_sum fun d _ => (billed i d h false w).trans (below i d h w hw)
    _ = 4 * seed h w := by simp

theorem terminalSource_of_billed (q : ℕ) (cap : Charge) (seed : Bool → Window → ℕ)
    (billed : Billed cap q)
    (below : ∀ (i : Fin 3) (d : Fin 4) (h : Bool) (w : Window), domain q w →
      cap i d h false w ≤ seed h w)
    (L : Bool → Window → ℕ)
    (hL : ∀ h w, domain q w → 3999 * 2^144 * (4 * seed h w) ≤ L h w * rowUnit gridUnit q) :
    TerminalSource q L := by
  intro i h w hw
  exact (Nat.mul_le_mul_left (3999 * 2^144) (charge_le_of_billed q cap seed billed below i h w hw)).trans
    (hL h w hw)

#print axioms charge_le_of_billed
#print axioms terminalSource_of_billed
end Sources
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
