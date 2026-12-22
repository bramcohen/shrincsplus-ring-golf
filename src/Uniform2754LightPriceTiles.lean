import Uniform2754LightSourcePrices
import Uniform2754LightWindowTile

/-! UNTESTED. Select split depths by the two fixed counts of a tile.
The stored price can be an upper estimate. -/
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

def priceTile (A : BankLoad) (t : Fin 28) (d : ℕ)
    (source : FittedLoad → Window → ℕ) (price : Window → ℕ) (k x : ℕ) :=
  windowTile (t.val+1) k x fun w =>
    decide (source (({ A with depth := d } : BankLoad).load t) w ≤ price w)

theorem price_of_tiles (A : BankLoad) (t : Fin 28)
    (source : FittedLoad → Window → ℕ) (price : Window → ℕ)
    (ok : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ d, A.priceTile t d source price k x = true) :
    ∀ w, domain (t.val+1) w → source (A.load t) w ≤ price w := by
  have tiles : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      windowTile (t.val+1) k x (fun w => decide (source (A.load t) w ≤ price w)) = true := by
    intro k hk x hx
    obtain ⟨d, hd⟩ := ok k hk x hx
    unfold priceTile at hd
    rwa [load_depth] at hd
  exact fun w hw => of_decide_eq_true (windowTiles_sound tiles w hw)

theorem unpacked_of_priceTiles (A : BankLoad) (t : Fin 28) (valid : (A.load t).Unpacked t)
    (first : Window → ℕ) (last : Bool → Window → ℕ)
    (low : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ d,
      A.priceTile t d FittedLoad.first first k x = true)
    (high : ∀ h, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ d,
      A.priceTile t d (fun F => F.last h) (last h) k x = true) :
    ((A.load t).upperSources first last).Unpacked t :=
  valid.upper first last (price_of_tiles A t FittedLoad.first first low)
    (fun h => price_of_tiles A t (fun F => F.last h) (last h) (high h))

#print axioms unpacked_of_priceTiles
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
