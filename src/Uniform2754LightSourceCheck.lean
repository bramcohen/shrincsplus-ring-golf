import Uniform2754LightSourceTile

/-! UNTESTED. One Boolean over all `(k, x)` of `sourceTile`, with the depth and selection plan given as
functions of `(k, x)`. `sourceCheck_sound` turns a true check into the `low` and `high` fields of
`BankLoad.LocalChecks` (for any `BankLoad`, so `A := packedAt cuts 0 base t`) through `sourceTiles_sound`.
No `sorry`. -/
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

def sourceCheck (A : BankLoad) (t : Fin 28) (first : Window → ℕ) (last : Bool → Window → ℕ)
    (useFirst : ℕ → ℕ → Bool) (dLow dFalse dTrue : ℕ → ℕ → ℕ) : Bool :=
  (List.range (t.val+1+1)).all fun k => (List.range (t.val+1-k+1)).all fun x =>
    sourceTile A t first last (useFirst k x) (dLow k x) (dFalse k x) (dTrue k x) k x

theorem sourceCheck_sound {A : BankLoad} {t : Fin 28} {first : Window → ℕ}
    {last : Bool → Window → ℕ} {useFirst : ℕ → ℕ → Bool} {dLow dFalse dTrue : ℕ → ℕ → ℕ}
    (ok : sourceCheck A t first last useFirst dLow dFalse dTrue = true) :
    (∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, A.FirstChoice t first k x) ∧
    (∀ h, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ d,
      A.priceTile t d (fun F => F.last h) (last h) k x = true) := by
  apply sourceTiles_sound (useFirst := useFirst) (dLow := dLow) (dFalse := dFalse) (dTrue := dTrue)
  intro k hk x hx
  simp only [sourceCheck, List.all_eq_true, List.mem_range] at ok
  exact ok k (by omega) x (by omega)

#print axioms sourceCheck_sound
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
