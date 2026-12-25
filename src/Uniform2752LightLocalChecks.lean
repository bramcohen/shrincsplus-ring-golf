import Uniform2752LightMixedStock
import Uniform2754LightStockCapTiles

/-! UNTESTED. Check the arrivals once at the largest load. Each cache may use a smaller limit if it serves only smaller loads. -/
set_option autoImplicit false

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

abbrev lastIndex : Fin 28 := ⟨27, by decide⟩

structure LocalChecks (t : Fin 28) (cuts : Thresholds) (base : Fin 3 → ℕ → Menu)
    (first : Window → ℕ) (last : Bool → Window → ℕ) (tags : FittedLoad.Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T : FittedLoad.Arrivals) (S : Stock)
    (a : ℕ → Fin 3 → ℕ) (cap : ℕ) : Prop where
  flight : 19 ≤ t.val → Reuse.Check grid cuts t
  low : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, (packedAt cuts 0 base t).FirstChoice t first k x
  high : ∀ h, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ d,
    (packedAt cuts 0 base t).priceTile t d (fun F => F.last h) (last h) k x = true
  tiles : ∀ i, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
    (pricedLoad t cuts base first last).stockCapTile t tags slots T i (S i) k x = true
  ends : ∀ i, (pricedLoad t cuts base first last).stockEnd t tags slots extra hits T i (S i) = true
  rows : ∀ b < 8, ∀ i,
    let F := pricedLoad t cuts base first last
    F.markedRowCheck t hits T (stockWeights F t tags slots extra S) b i (a b i) = true
  total : FittedLoad.markedAllocation a cap = true

theorem LocalChecks.block {t : Fin 28} {cuts : Thresholds} {base : Fin 3 → ℕ → Menu}
    {first : Window → ℕ} {last : Bool → Window → ℕ} {tags : FittedLoad.Tags}
    {slots extra hits : Fin 3 → ℕ → ℕ} {T : FittedLoad.Arrivals} {saved : Stock} {keep : KeepTriple}
    {a : ℕ → Fin 3 → ℕ} {cap q : ℕ}
    (row : LocalChecks t cuts base first last tags slots extra hits
      (FittedLoad.sharedArrivals lastIndex t T) (mixedStock base keep saved) a cap)
    (arr : FittedLoad.TenStripes lastIndex T) (cache : CacheValid base keep saved q)
    (size : t.val+1 ≤ q) (lo : 3 ≤ t.val) : BudgetBlock t.val (t.val+1) cap := by
  have le : t.val ≤ lastIndex.val := by
    change t.val ≤ 27
    omega
  have full : StockRow t cuts base first last tags slots extra hits
      (FittedLoad.sharedArrivals lastIndex t T) (mixedStock base keep saved) a cap :=
    ⟨row.flight, row.low, row.high, fun i =>
      arr.caps (pricedLoad t cuts base first last) t le tags slots extra hits i
        (mixedStock base keep saved i) (row.tiles i) (row.ends i), row.rows, row.total⟩
  exact (full.supplied (cache.stock t cuts first last) size).block lo

#print axioms LocalChecks.block
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
