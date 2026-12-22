import Uniform2754LightFirstChoice
import Uniform2754LightPriceTiles

/-! UNTESTED. One Boolean per fixed `(k, x)` covering the three source checks of `BankLoad.LocalChecks`:
the first-price choice (`FirstChoice`) and the two high price tiles (`h = false` and `h = true`). The depths
are explicit arguments, and `useFirst` selects between the dense first-price tile and the paid tile for the
first choice. `sourceTile_sound` extracts `FirstChoice` and one `priceTile` per `h`; `sourceTiles_sound`
turns tests at all `(k, x)` into the `low` and `high` fields of `LocalChecks`. No `sorry`. -/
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

def sourceTile (A : BankLoad) (t : Fin 28) (first : Window → ℕ) (last : Bool → Window → ℕ)
    (useFirst : Bool) (dLow dFalse dTrue k x : ℕ) : Bool :=
  (if useFirst = true then A.firstPriceTile t dLow first k x
    else ((({ A with depth := dLow } : BankLoad).load t).inputs t).paidTile (t.val+1) first k x) &&
  A.priceTile t dFalse (fun F => F.last false) (last false) k x &&
  A.priceTile t dTrue (fun F => F.last true) (last true) k x

theorem sourceTile_sound {A : BankLoad} {t : Fin 28} {first : Window → ℕ}
    {last : Bool → Window → ℕ} {useFirst : Bool} {dLow dFalse dTrue k x : ℕ}
    (ok : sourceTile A t first last useFirst dLow dFalse dTrue k x = true) :
    A.FirstChoice t first k x ∧
      ∀ h, ∃ d, A.priceTile t d (fun F => F.last h) (last h) k x = true := by
  simp only [sourceTile, Bool.and_eq_true] at ok
  obtain ⟨⟨lo, hf⟩, ht⟩ := ok
  refine ⟨?_, fun h => ?_⟩
  · by_cases hu : useFirst = true
    · rw [if_pos hu] at lo
      exact ⟨dLow, Or.inl lo⟩
    · rw [if_neg hu] at lo
      exact ⟨dLow, Or.inr lo⟩
  · cases h
    · exact ⟨dFalse, hf⟩
    · exact ⟨dTrue, ht⟩

theorem sourceTiles_sound {A : BankLoad} {t : Fin 28} {first : Window → ℕ}
    {last : Bool → Window → ℕ} {useFirst : ℕ → ℕ → Bool} {dLow dFalse dTrue : ℕ → ℕ → ℕ}
    (ok : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      sourceTile A t first last (useFirst k x) (dLow k x) (dFalse k x) (dTrue k x) k x = true) :
    (∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, A.FirstChoice t first k x) ∧
    (∀ h, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ d,
      A.priceTile t d (fun F => F.last h) (last h) k x = true) :=
  ⟨fun k hk x hx => (sourceTile_sound (ok k hk x hx)).1,
   fun h k hk x hx => (sourceTile_sound (ok k hk x hx)).2 h⟩

#print axioms sourceTile_sound
#print axioms sourceTiles_sound
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
