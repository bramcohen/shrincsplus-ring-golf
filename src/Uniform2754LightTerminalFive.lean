import Uniform2754LightFirstFive
import Uniform2754LightTerminalCeiling

/-! UNTESTED. `TerminalSource 5` from the merged five-digit bound `merged_five_le` with `j = false`.  The limit is the
rounded-up `3999 * 2^144 * fiveSeed h k` against `rowUnit gridUnit 5`, via `four_round`; it is zero for the remaining
cases.  Same shape as `terminalSource_four`.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
namespace Sources

def terminalFiveLimit : Bool → ℕ → ℕ
  | false, 0 => 3999 * 2^144 * 145 / 10^18 + 1
  | false, 1 => 3999 * 2^144 * 950 / 10^18 + 1
  | false, 2 => 3999 * 2^144 * 1110 / 10^18 + 1
  | false, 3 => 3999 * 2^144 * 520 / 10^18 + 1
  | true, 0 => 3999 * 2^144 * 12 / 10^20 + 1
  | true, 1 => 3999 * 2^144 * 10 / 10^20 + 1
  | _, _ => 0

theorem terminal_five_seed (h : Bool) (k : ℕ) :
    3999 * 2^144 * fiveSeed h k ≤ terminalFiveLimit h k * rowUnit gridUnit 5 := by
  match h, k with
  | false, 0 => exact four_round (3999 * 2^144) 145 (rowUnit gridUnit 5) (10^18) (by decide)
  | false, 1 => exact four_round (3999 * 2^144) 950 (rowUnit gridUnit 5) (10^18) (by decide)
  | false, 2 => exact four_round (3999 * 2^144) 1110 (rowUnit gridUnit 5) (10^18) (by decide)
  | false, 3 => exact four_round (3999 * 2^144) 520 (rowUnit gridUnit 5) (10^18) (by decide)
  | true, 0 => exact four_round (3999 * 2^144) 12 (rowUnit gridUnit 5) (10^20) (by decide)
  | true, 1 => exact four_round (3999 * 2^144) 10 (rowUnit gridUnit 5) (10^20) (by decide)
  | false, n+4 => simp [fiveSeed, terminalFiveLimit]
  | true, n+2 => simp [fiveSeed, terminalFiveLimit]

theorem charge_five_le (i : Fin 3) (h : Bool) (w : Window) (hw : domain 5 w) :
    charge i 5 h w ≤ fiveSeed h w.k := by
  have e : charge i 5 h w = ∑ d : Fin 4, fast 5 gridUnit i 5 d h false w := rfl
  rw [e]
  simpa only [Bool.or_false] using merged_five_le i h false w hw

theorem terminalSource_five : TerminalSource 5 (fun h w => terminalFiveLimit h w.k) :=
  terminalSource_of_charge_le 5 (fun h w => fiveSeed h w.k) charge_five_le _
    (fun h w _ => terminal_five_seed h w.k)

#print axioms terminal_five_seed
#print axioms charge_five_le
#print axioms terminalSource_five
end Sources
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
