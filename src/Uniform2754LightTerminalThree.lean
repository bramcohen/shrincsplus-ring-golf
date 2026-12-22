import Uniform2754T2Sources
import Uniform2754ChainRadiusProofJointShiftLightDoor
import Uniform2754ChainRadiusProofJointShiftLightCeiling

/-! UNTESTED. `TerminalSource 3 L` from the load-three ceiling.  The terminal charge is the sum over the four
digits of `fast 5 gridUnit i 3 d h false w`; `applyCeiling` bounds each by `ceilingThree`, and `seedLe` bounds that by
`seedCap h w` on tagged windows (`domain 3 w` is `tagged 3 w`), which is `0` for `h = true`.  So the source holds as soon
as the digit limit `L h w` covers `3999 * 2^144 * 4 * seedCap h w` against `rowUnit gridUnit 3`.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open scoped Classical
noncomputable section
namespace Sources

theorem tagged_of_domain (w : Window) (h : domain 3 w) : tagged 3 w := by
  obtain ⟨v, a, b, c, d1, d2, d3⟩ := h
  exact ⟨v, by omega, by omega, by omega, d1, d2, d3⟩

theorem charge_three_le (i : Fin 3) (h : Bool) (w : Window) (hw : domain 3 w) :
    charge i 3 h w ≤ 4 * seedCap h w := by
  have e : charge i 3 h w = ∑ d : Fin 4, fast 5 gridUnit i 3 d h false w := rfl
  rw [e]
  calc ∑ d : Fin 4, fast 5 gridUnit i 3 d h false w ≤ ∑ d : Fin 4, seedCap h w :=
        sum_le_sum fun d _ =>
          (applyCeiling i d h false w).trans (seedLe i d h w (tagged_of_domain w hw))
    _ = 4 * seedCap h w := by simp

theorem terminalSource_three (L : Bool → Window → ℕ)
    (hL : ∀ h w, domain 3 w → 3999 * 2^144 * (4 * seedCap h w) ≤ L h w * rowUnit gridUnit 3) :
    TerminalSource 3 L := by
  intro i h w hw
  exact (Nat.mul_le_mul_left (3999 * 2^144) (charge_three_le i h w hw)).trans (hL h w hw)

#print axioms charge_three_le
#print axioms terminalSource_three
end Sources
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
