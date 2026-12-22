import Uniform2754LightFirstFour
import Uniform2754LightTerminalCeiling

/-! UNTESTED. `TerminalSource 4` from the merged four-digit bound `merged_four_le` with `j = false`.  The limit is the
rounded-up `3999 * 2^144 * fourSeed h k` against `rowUnit gridUnit 4`, via `four_round`; it is zero for `k ≥ 3`.
No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
namespace Sources

def terminalFourLimit : Bool → ℕ → ℕ
  | false, 0 => 3999 * 2^144 * 31 / 10^18 + 1
  | false, 1 => 3999 * 2^144 * 380 / 10^18 + 1
  | false, 2 => 3999 * 2^144 * 2400 / 10^18 + 1
  | true, 0 => 3999 * 2^144 * 2 / 10^20 + 1
  | true, 1 => 3999 * 2^144 * 4 / 10^20 + 1
  | true, 2 => 3999 * 2^144 * 5 / 10^20 + 1
  | _, _ => 0

theorem terminal_four_seed (h : Bool) (k : ℕ) :
    3999 * 2^144 * fourSeed h k ≤ terminalFourLimit h k * rowUnit gridUnit 4 := by
  match h, k with
  | false, 0 => exact four_round (3999 * 2^144) 31 (rowUnit gridUnit 4) (10^18) (by decide)
  | false, 1 => exact four_round (3999 * 2^144) 380 (rowUnit gridUnit 4) (10^18) (by decide)
  | false, 2 => exact four_round (3999 * 2^144) 2400 (rowUnit gridUnit 4) (10^18) (by decide)
  | true, 0 => exact four_round (3999 * 2^144) 2 (rowUnit gridUnit 4) (10^20) (by decide)
  | true, 1 => exact four_round (3999 * 2^144) 4 (rowUnit gridUnit 4) (10^20) (by decide)
  | true, 2 => exact four_round (3999 * 2^144) 5 (rowUnit gridUnit 4) (10^20) (by decide)
  | false, n+3 => simp [fourSeed, terminalFourLimit]
  | true, n+3 => simp [fourSeed, terminalFourLimit]

theorem charge_four_le (i : Fin 3) (h : Bool) (w : Window) (hw : domain 4 w) :
    charge i 4 h w ≤ fourSeed h w.k := by
  have e : charge i 4 h w = ∑ d : Fin 4, fast 5 gridUnit i 4 d h false w := rfl
  rw [e]
  simpa only [Bool.or_false] using merged_four_le i h false w hw

theorem terminalSource_four : TerminalSource 4 (fun h w => terminalFourLimit h w.k) :=
  terminalSource_of_charge_le 4 (fun h w => fourSeed h w.k) charge_four_le _
    (fun h w _ => terminal_four_seed h w.k)

#print axioms terminal_four_seed
#print axioms charge_four_le
#print axioms terminalSource_four
end Sources
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
