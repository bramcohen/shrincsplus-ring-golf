import Uniform2752LightSixStock

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightSparseStock` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. The untrusted index may miss, collide or return an out-of-range slot. Mismatches fall back to direct evaluation. Only stored entries need proofs. -/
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


open _root_.Uniform2754.LightMatrixBank (sixTest)

structure StockKey where
  width : Fin 3
  stage : ℕ
  k : ℕ
  n : ℕ
  e : ℕ
  deriving DecidableEq

structure SparseStock where
  size : ℕ
  key : Fin size → StockKey
  values : Fin size → ℕ → ℕ
  index : StockKey → ℕ

namespace SparseStock

def keep (C : SparseStock) : KeepTriple := fun i b k n e =>
  let x : StockKey := ⟨i,b,k,n,e⟩
  if h : C.index x < C.size then decide (C.key ⟨C.index x,h⟩ = x) else false

def words (C : SparseStock) : SixValues := fun i b k n e =>
  let x : StockKey := ⟨i,b,k,n,e⟩
  if h : C.index x < C.size then C.values ⟨C.index x,h⟩ else fun _ => 0

def test (C : SparseStock) (base : Fin 3 → ℕ → Menu) (j : Fin C.size) :=
  let x := C.key j
  sixTest (pairedClassBank x.width x.stage) (occupancyMenu base x.width x.stage)
    x.k x.n x.e (C.values j)

theorem valid (C : SparseStock) (base : Fin 3 → ℕ → Menu)
    (ok : ∀ j, C.test base j = true) (q : ℕ) :
    CacheValid base C.keep (sixStock base C.words) q := by
  apply six_cache
  intro i b _ _ k _ n _ e _ used
  let x : StockKey := ⟨i,b,k,n,e⟩
  change (if h : C.index x < C.size then decide (C.key ⟨C.index x,h⟩ = x) else false) = true at used
  by_cases h : C.index x < C.size
  · let j : Fin C.size := ⟨C.index x,h⟩
    have matchKey : C.key j = x := by
      rw [dif_pos h] at used
      exact of_decide_eq_true used
    have row := ok j
    rw [test, matchKey] at row
    unfold x at h
    simp only [words, dif_pos h]
    exact row
  · simp [h] at used

#print axioms valid
end SparseStock
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
