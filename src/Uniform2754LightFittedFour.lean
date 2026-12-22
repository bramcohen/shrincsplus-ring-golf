import Uniform2754LightPackedSource
import Uniform2754LightFittedLoad

/-! UNTESTED. The first and terminal limits may vary by window.
Both are certified by the packed row checks. -/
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

def four (L : Window → ℕ) (Z : Bool → Window → ℕ) (bases : Fin 3 → ℕ → Menu) :=
  savedLoad 3 L Z bases

theorem four_valid {L : Window → ℕ} {Z : Bool → Window → ℕ}
    (first : PackedFirst 4 L) (last : PackedTerminal 4 Z) (bases : Fin 3 → ℕ → Menu) :
    (four L Z bases).Valid 3 :=
  savedLoad_valid 3 (by decide) L Z first.source last.source bases

theorem joined_four {L : Window → ℕ} {Z : Bool → Window → ℕ}
    (first : PackedFirst 4 L) (last : PackedTerminal 4 Z) (bases : Fin 3 → ℕ → Menu) :
    joined 3 ≤ (((four L Z bases).inputs 3).ceiling 3 : ℚ) / 10^9 :=
  TicketInputs.joined_le (t := 3) (by decide) (valid_inputs (four_valid first last bases))

#print axioms joined_four
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
