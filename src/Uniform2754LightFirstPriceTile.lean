import Uniform2754LightFirstTotal
import Uniform2754LightPriceTiles

/-! UNTESTED. A nonempty occupancy has two possible marked labels
instead of four. Empty occupancies have only label zero. -/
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

def firstPriceTile (A : BankLoad) (t : Fin 28) (d : ℕ)
    (cache : Window → ℕ) (k x : ℕ) :=
  let first := (({ A with depth := d } : BankLoad).load t).first
  (List.range (t.val+1-k-x+1)).all fun y =>
  (List.range (t.val+1-k-x-y+1)).all fun z =>
  (List.range (min x 1+1)).all fun a =>
  (List.range (min y 1+1)).all fun b =>
  (List.range (min z 1+1)).all fun c =>
    decide (first (Paired.Duty.start ⟨⟨k,x,y,z⟩,a,b,c⟩) ≤ cache ⟨k,x,y,z,a,b,c⟩ + 0)

theorem firstCache_of_tiles (A : BankLoad) (t : Fin 28) (cache : Window → ℕ)
    (ok : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ d, A.firstPriceTile t d cache k x = true) :
    ∀ k ≤ t.val+1, FitMenu.firstCacheSlice (t.val+1) (A.load t).first cache k = true := by
  intro k hk
  unfold FitMenu.firstCacheSlice prefixSlice
  rw [List.all_eq_true]
  intro x hx
  have hx' := List.mem_range.mp hx
  obtain ⟨d, tile⟩ := ok k hk x (by omega)
  unfold firstPriceTile at tile
  rw [load_depth] at tile
  exact tile

#print axioms firstCache_of_tiles
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
