import Uniform2752LightAutoStock
import Uniform2754LightMixedSupply

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightMixedStock` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. A cache decision is local to one width, stage and triple. The load index and fitted tags remain outside the cache key. -/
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

abbrev KeepTriple := Fin 3 → ℕ → ℕ → ℕ → ℕ → Bool

def mixedStock (base : Fin 3 → ℕ → Menu) (keep : KeepTriple) (saved : Stock) : Stock :=
  fun i b => FitMenu.mixedSupply (classBank i b) (occupancyMenu base i b) (keep i b) (saved i b)

def CacheValid (base : Fin 3 → ℕ → Menu) (keep : KeepTriple) (saved : Stock) (q : ℕ) : Prop :=
  ∀ i b, 1 ≤ b → b ≤ 6 → ∀ k ≤ q, ∀ n ≤ q-k, ∀ e ≤ n, keep i b k n e = true →
    FitMenu.supplyTest (classBank i b) (occupancyMenu base i b) (saved i b) k n e = true

theorem CacheValid.stock {base : Fin 3 → ℕ → Menu} {keep : KeepTriple} {saved : Stock} {q : ℕ}
    (ok : CacheValid base keep saved q) (t : Fin 28) (cuts : Thresholds)
    (first : Window → ℕ) (last : Bool → Window → ℕ) (i : Fin 3) :
    (pricedLoad t cuts base first last).MatrixStock q i (mixedStock base keep saved i) :=
  fun b lo hi => (classBank_valid i b q).mixed (occupancyMenu base i b)
    (keep i b) (saved i b) (ok i b lo hi)

#print axioms CacheValid.stock
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
