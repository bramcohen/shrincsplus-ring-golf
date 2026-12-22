import Uniform2754LightSourceDepth
import Uniform2754LightPaidLoop

/-! UNTESTED. The either-flag source check at the default depth. `sourceEither` tries `useFirst = true` and then `false` with
all three depths `0`; `sourceEither_iff` shows it is equivalent to the free-flag, free-depth witness (`sources_default`), so
`sources_of_either` gives the `sources` premise of `terminal_of_strips` from one such Boolean per `(k, x)`. The tiles it
evaluates are the numeric ones of `DigitLoop`, `FirstLoop` and `PaidLoop`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad

/-- The check for either `useFirst` flag at the default depth `0`; `||` stops at the first flag that passes. -/
def sourceEither (A : BankLoad) (t : Fin 28) (first : Window → ℕ) (last : Bool → Window → ℕ)
    (k x : ℕ) : Bool :=
  A.sourceTile t first last true 0 0 0 k x || A.sourceTile t first last false 0 0 0 k x

theorem sourceEither_iff (A : BankLoad) (t : Fin 28) (first : Window → ℕ) (last : Bool → Window → ℕ)
    (k x : ℕ) :
    sourceEither A t first last k x = true ↔
      ∃ u dLow dFalse dTrue, A.sourceTile t first last u dLow dFalse dTrue k x = true := by
  rw [sources_default]
  unfold sourceEither
  rw [Bool.or_eq_true]
  constructor
  · rintro (h | h)
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  · rintro ⟨u, h⟩
    cases u
    · exact Or.inr h
    · exact Or.inl h

/-- The `sources` premise of `terminal_of_strips` from one default-depth check per `(k, x)`. -/
theorem sources_of_either (A : BankLoad) (t : Fin 28) (first : Window → ℕ) (last : Bool → Window → ℕ)
    (ok : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, sourceEither A t first last k x = true) :
    ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ u dLow dFalse dTrue,
      A.sourceTile t first last u dLow dFalse dTrue k x = true :=
  fun k hk x hx => (sourceEither_iff A t first last k x).mp (ok k hk x hx)

#print axioms sourceEither_iff
#print axioms sources_of_either
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
