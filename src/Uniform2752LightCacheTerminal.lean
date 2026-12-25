import Uniform2752LightLocalChecks
import Uniform2754LightRateCache
import Uniform2754LightLoadPlan
import Uniform2754LightThreeSupplied
import Uniform2752LightTerminalAt

/-! UNTESTED (never built; no toolchain). Self-contained, allowance-parametric port of the 2,753 module `Uniform2754LightCacheTerminal`: the allowance is the argument `A`; the allowance-free defs are copied here from the original instead of imported. Original note: UNTESTED. The shared rate checks cover every later load. A separate matrix cache can be selected per menu family, with uncached triples evaluated on demand. -/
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

open FittedLoad (Arrivals KeepRate PositiveData rateTest compactArrivals positiveData rateData
  TenStripes sharedArrivals)

def sharedRates (keep : KeepRate) (X : PositiveData) : Arrivals :=
  compactArrivals (lastIndex.val+1) (positiveData (rateData keep X))

theorem terminal_of_caches_at (A : ℕ) {ι : Type} (cap : ℕ → ℕ)
    (rates : KeepRate) (X : PositiveData)
    (early : ∀ i b, 2 ≤ b → b ≤ 4 → ∀ r ≤ 28, rateTest rates X i b r = true)
    (late : ∀ r ≤ 28, rateTest rates X 0 5 r = true)
    (base : ι → Fin 3 → ℕ → Menu) (keep : ι → KeepTriple) (saved : ι → Stock)
    (limit : ι → ℕ) (pick : Fin 28 → ι)
    (cache : ∀ j, CacheValid (base j) (keep j) (saved j) (limit j))
    (size : ∀ t : Fin 28, 3 ≤ t.val → t.val+1 ≤ limit (pick t))
    (three : ∃ p tags hits a, FittedLoad.ThreeSupplied p tags hits a (cap 3))
    (rows : ∀ t : Fin 28, 3 ≤ t.val → ∃ cuts first last tags slots extra hits a,
      LocalChecks t cuts (base (pick t)) first last tags slots extra hits
        (sharedArrivals lastIndex t (sharedRates rates X))
        (mixedStock (base (pick t)) (keep (pick t)) (saved (pick t))) a (cap (t.val+1)))
    (room : loadPlanCheckAt (A := A) cap = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ A := by
  have arr : TenStripes lastIndex (sharedRates rates X) :=
    FittedLoad.TenStripes.of_rates (top := lastIndex) early late
  obtain ⟨_, _, _, _, start⟩ := three
  refine terminal_of_load_plan_at (A := A) cap start.paid ?_ room
  intro t lo
  obtain ⟨_, _, _, _, _, _, _, _, row⟩ := rows t lo
  exact row.block arr (cache (pick t)) (size t lo) lo

#print axioms terminal_of_caches_at
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

