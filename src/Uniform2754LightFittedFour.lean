import Uniform2754LightTerminalFour
import Uniform2754LightFittedLoad

/-! UNTESTED. A zero field is raised to one. Positive occupancy
bases are unchanged and no prices, transitions or extra prefix
tables have to be supplied. The final ceiling is still symbolic. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FittedLoad

def savedLoad (t : Fin 28) (first : Window → ℕ) (last : Bool → Window → ℕ)
    (bases : Fin 3 → ℕ → Menu) : FittedLoad where
  cuts := settingsAt t
  first := first
  last := last
  base := fun i m g j => max 1 (bases i m g j)

theorem savedLoad_valid (t : Fin 28) (hi : t.val ≤ 18)
    (first : Window → ℕ) (last : Bool → Window → ℕ)
    (hf : FirstSource (t.val+1) first) (hl : TerminalSource (t.val+1) last)
    (bases : Fin 3 → ℕ → Menu) : (savedLoad t first last bases).Valid t := by
  refine ⟨hf, hl, ?_, fun _ => rfl, ?_, ?_⟩
  · intro i m _ g j _
    exact Nat.zero_lt_one.trans_le (le_max_left 1 (bases i m g j))
  · intro bad
    exact False.elim ((Nat.not_lt_of_ge hi) bad)
  · intro bad
    exact False.elim ((Nat.not_lt_of_ge hi) bad)

def four (bases : Fin 3 → ℕ → Menu) :=
  savedLoad 3 (fun w => firstFourLimit w.k) (fun h w => terminalFourLimit h w.k) bases

theorem four_valid (bases : Fin 3 → ℕ → Menu) : (four bases).Valid 3 :=
  savedLoad_valid 3 (by decide) (fun w => firstFourLimit w.k)
    (fun h w => terminalFourLimit h w.k) firstSource_four terminalSource_four bases

theorem joined_four (bases : Fin 3 → ℕ → Menu) :
    joined 3 ≤ (((four bases).inputs 3).ceiling 3 : ℚ) / 10^9 :=
  TicketInputs.joined_le (t := 3) (by decide) (valid_inputs (four_valid bases))

#print axioms joined_four
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
