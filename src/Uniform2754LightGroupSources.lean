import Uniform2754LightGroupFees
import Uniform2754LightDirectSources

/-! UNTESTED. All widths share the same lanes. The first payment
also reuses the incoming-false terminal weights and group cache. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later WideFinal
noncomputable section
set_option maxHeartbeats 3000000

structure SourceCache where
  cold : Window → ℕ → ℕ → ℕ
  hot : Window → ℕ → ℕ → ℕ
  quiet : Window → ℕ → ℕ → ℕ
  weight : Bool → Fin 3 → Fin 4 → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  groups : Bool → GroupCache

namespace SourceCache

def cells (C : SourceCache) (q : ℕ) (h : Bool) (i : Fin 3) : CellMirrors :=
  ⟨C.cold, C.hot, C.quiet, C.weight h i, indexedFee gridUnit q (C.groups h)⟩

def table (C : SourceCache) (q : ℕ) (h : Bool) :=
  rankFeeTable gridUnit q (lowFees q (C.groups h)) (tailFees q (C.groups h))

structure Valid (C : SourceCache) (q : ℕ) : Prop where
  cold : ∀ z : Window, z.k+z.x ≤ q → ∀ a j, a ≤ 25 → a+j+z.x ≤ q-z.k →
    coldRows q 0 z 0 0 a j ≤ C.cold z a j
  lanes : ∀ z : Window, nearWindow z = z → z.k+z.x ≤ q → ∀ t k, t ≤ 25 → t+k ≤ z.x →
    hotRows q 0 z 0 0 t k ≤ C.hot z t k ∧ quietRows q 0 z 0 0 t k ≤ C.quiet z t k
  weight : ∀ h i (d : Fin 4) k e l, k+e+l ≤ q → ∀ s ≤ k+e+l, ∀ m < 16,
    let mask := LightMaskList.maskOf m
    let due := Partial.due h d mask
    let b := q-(k+e+l)
    d ∈ mask → s+b+due.card ≤ q → due.card*2 ≤ e+l → e+l < 26+due.card*2 →
    WideFinal.weight 5 (Event.width i) k (fun t => if t then l else e)
      q b (e+l) s due mask ≤ C.weight h i d k e l s m
  groups : ∀ h, CacheBound q h (C.groups h)

theorem Valid.cells_ok {C : SourceCache} {q : ℕ} (ok : C.Valid q) (h fst : Bool) (i : Fin 3) :
    (C.cells q h i).Valid (C.table q h) i q h fst := by
  refine ⟨ok.cold, ok.lanes, ?_, ?_⟩
  · intro d k e l fit s hs m hm
    dsimp only
    intro hd _ a b c
    exact ok.weight h i d k e l fit s hs m hm hd a b c
  · intro d b s _ m _ _ p y D gap _ _ _
    exact (indexedFee_eq gridUnit q (C.groups h) d b s m p y D gap).symm.le

theorem Valid.sources {C : SourceCache} {q : ℕ} (ok : C.Valid q) (depth : ℕ) (hq : q ≤ 28) :
    FirstSource q (CellMirrors.common (C.cells q false) depth q false true) ∧
    TerminalSource q (fun h w => CellMirrors.common (C.cells q h) depth q h false w * 3999) := by
  have fees (h : Bool) : FeeTableBound gridUnit q h (C.table q h) :=
    cache_fees gridUnit q h _ (ok.groups h)
  exact ⟨CellMirrors.first_direct depth q hq _ _ (fees false) (ok.cells_ok false true),
    CellMirrors.terminal_direct depth q hq _ _ fees (fun h => ok.cells_ok h false)⟩

#print axioms Valid.sources
end SourceCache
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
