import Uniform2752LightPairedStock
import Uniform2752LightMixedStock

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightPairedMixed` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. The mixed stock verified against the paired class bank. `pairedMixedStock` is `mixedStock` with
`pairedClassBank` (the three-pair `fullBank`) as the bank, equal to it (`pairedMixedStock_eq`);
`PairedCacheValid` states the cache decisions against `supplyTest` on `pairedClassBank`, implies `CacheValid`
(`PairedCacheValid.cacheValid`), and `PairedCacheValid.stock` gives the `MatrixStock` of the mixed stock.
No `sorry`. -/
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

def pairedMixedStock (base : Fin 3 → ℕ → Menu) (keep : KeepTriple) (saved : Stock) : Stock :=
  fun i b => FitMenu.mixedSupply (pairedClassBank i b) (occupancyMenu base i b) (keep i b) (saved i b)

theorem pairedMixedStock_eq (base : Fin 3 → ℕ → Menu) (keep : KeepTriple) (saved : Stock) :
    pairedMixedStock base keep saved = mixedStock base keep saved := by
  funext i b
  unfold pairedMixedStock mixedStock
  rw [pairedClassBank_eq]

def PairedCacheValid (base : Fin 3 → ℕ → Menu) (keep : KeepTriple) (saved : Stock) (q : ℕ) : Prop :=
  ∀ i b, 1 ≤ b → b ≤ 6 → ∀ k ≤ q, ∀ n ≤ q-k, ∀ e ≤ n, keep i b k n e = true →
    FitMenu.supplyTest (pairedClassBank i b) (occupancyMenu base i b) (saved i b) k n e = true

theorem PairedCacheValid.cacheValid {base : Fin 3 → ℕ → Menu} {keep : KeepTriple} {saved : Stock}
    {q : ℕ} (ok : PairedCacheValid base keep saved q) : CacheValid base keep saved q := by
  intro i b lo hi k hk n hn e he kept
  have := ok i b lo hi k hk n hn e he kept
  rwa [pairedClassBank_eq] at this

theorem PairedCacheValid.stock {base : Fin 3 → ℕ → Menu} {keep : KeepTriple} {saved : Stock} {q : ℕ}
    (ok : PairedCacheValid base keep saved q) (t : Fin 28) (cuts : Thresholds)
    (first : Window → ℕ) (last : Bool → Window → ℕ) (i : Fin 3) :
    (pricedLoad t cuts base first last).MatrixStock q i (pairedMixedStock base keep saved i) := by
  rw [pairedMixedStock_eq]
  exact ok.cacheValid.stock t cuts first last i

#print axioms pairedMixedStock_eq
#print axioms PairedCacheValid.cacheValid
#print axioms PairedCacheValid.stock
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
