import Uniform2754LightSourceTile
import Uniform2754LightFirstPriceTile

/-! UNTESTED. The depth argument of `priceTile`, `firstPriceTile` and `sourceTile` only chooses a cheaper digit split
(`load_depth`), so the tests do not depend on it. `sourceTile_depth` states that, and `sources_default` reduces the
`exists flag d f g` premise of `terminal_of_strips` to one fixed default depth `0` for all three tiles: only the
`useFirst` flag stays free. No `sorry`. -/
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

theorem priceTile_depth (A : BankLoad) (t : Fin 28) (d d' : ℕ)
    (source : FittedLoad → Window → ℕ) (price : Window → ℕ) (k x : ℕ) :
    A.priceTile t d source price k x = A.priceTile t d' source price k x := by
  unfold priceTile
  simp only [load_depth]

theorem firstPriceTile_depth (A : BankLoad) (t : Fin 28) (d d' : ℕ) (cache : Window → ℕ) (k x : ℕ) :
    A.firstPriceTile t d cache k x = A.firstPriceTile t d' cache k x := by
  unfold firstPriceTile
  simp only [load_depth]

theorem sourceTile_depth (A : BankLoad) (t : Fin 28) (first : Window → ℕ) (last : Bool → Window → ℕ)
    (u : Bool) (dLow dFalse dTrue dLow' dFalse' dTrue' k x : ℕ) :
    A.sourceTile t first last u dLow dFalse dTrue k x =
      A.sourceTile t first last u dLow' dFalse' dTrue' k x := by
  unfold sourceTile
  rw [priceTile_depth A t dFalse dFalse', priceTile_depth A t dTrue dTrue',
    firstPriceTile_depth A t dLow dLow']
  simp only [load_depth]

theorem sources_default (A : BankLoad) (t : Fin 28) (first : Window → ℕ) (last : Bool → Window → ℕ)
    (k x : ℕ) :
    (∃ u dLow dFalse dTrue, A.sourceTile t first last u dLow dFalse dTrue k x = true) ↔
      ∃ u, A.sourceTile t first last u 0 0 0 k x = true := by
  constructor
  · rintro ⟨u, a, b, c, h⟩
    exact ⟨u, by rw [sourceTile_depth A t first last u 0 0 0 a b c k x]; exact h⟩
  · rintro ⟨u, h⟩
    exact ⟨u, 0, 0, 0, h⟩

#print axioms sources_default
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
