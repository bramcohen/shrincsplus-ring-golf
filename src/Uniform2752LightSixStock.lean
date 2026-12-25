import Uniform2754LightSixRead
import Uniform2752LightPairedMixed

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightSixStock` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. Reconstruct the cheap entries and terminal scalar. Only the twelve full folds are supplied and checked for a retained triple. -/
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


open _root_.Uniform2754.LightMatrixBank (Bank continuation ticketTail sixRead sixTest)
open _root_.Uniform2754.LightKernelWords (foldCheck)

abbrev SixValues := Fin 3 → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

def sixSupply (M : Bank) (p : Menu) (v : ℕ → ℕ → ℕ → ℕ → ℕ) : FitMenu.MatrixSupply where
  lanes := fun h k n e => sixRead M p k n e (v k n e) h
  last := fun k n e => ticketTail M p k n e (min (k+n) 2)

theorem sixSupply_test (M : Bank) (p : Menu) (v : ℕ → ℕ → ℕ → ℕ → ℕ) (k n e : ℕ)
    (ok : sixTest M p k n e (v k n e) = true) :
    FitMenu.supplyTest M p (sixSupply M p v) k n e = true := by
  have side (h : Bool) :
      foldCheck (_root_.Uniform2754.LightMatrixBank.continuation M h) p k n e ((sixSupply M p v).lanes h k n e) = true := by
    simp only [foldCheck, List.all_eq_true, List.mem_range, beq_iff_eq]
    intro g hg d hd
    exact _root_.Uniform2754.LightMatrixBank.sixRead_eq M p k n e _ ok h g d hg hd
  rw [FitMenu.supplyTest, side false, side true]
  simp [sixSupply]

def sixStock (base : Fin 3 → ℕ → Menu) (v : SixValues) : Stock :=
  fun i b => sixSupply (pairedClassBank i b) (occupancyMenu base i b) (v i b)

theorem six_cache (base : Fin 3 → ℕ → Menu) (v : SixValues) (keep : KeepTriple) (q : ℕ)
    (ok : ∀ i b, 1 ≤ b → b ≤ 6 → ∀ k ≤ q, ∀ n ≤ q-k, ∀ e ≤ n, keep i b k n e = true →
      sixTest (pairedClassBank i b) (occupancyMenu base i b) k n e (v i b k n e) = true) :
    CacheValid base keep (sixStock base v) q := by
  apply PairedCacheValid.cacheValid
  intro i b lo hi k hk n hn e he kept
  exact sixSupply_test _ _ (v i b) k n e (ok i b lo hi k hk n hn e he kept)

#print axioms six_cache
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
