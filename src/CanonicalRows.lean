import ModelFinish
import FiniteAlphabet
namespace Short2755.Primary.Trio.Track.Both
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 150000
set_option maxRecDepth 10000
variable (i : Fin 31)

def seamCost (p : Phys) := if h : Trio.exceptional p then directCost i p h else 0

theorem branch (f : Bool → ℚ) (b : Bool) :
    f b ≤ if b then max 0 (f true) else max (max 0 (f true)) (f false) := by
  cases b <;> exact le_max_right _ _

def assembled (f : Bool → ℚ) (g : Phys → ℚ)
    (hg : ∀ p (h : Trio.exceptional p), directCost i p h ≤ g p)
    (hf : ∀ p, ¬Trio.exceptional p → ∃ w, Block.realized p (aliasSide p) (load i) w ∧
        Block.total (load i) (aliasSide p) w (curve i) ≤ f (aliasSide p)) : ModelRow i where
  seven := max 0 (f true)
  eight := max (max 0 (f true)) (f false)
  wrap := Block.roof g
  nn := le_max_left _ _
  order := le_max_left _ _
  wrapNN := Block.roofZero _
  capWrap p hp := (hg p hp).trans (Block.roofAt _ p)
  models p h := by
    obtain ⟨w,hw,t⟩ := hf p h
    exact ⟨w,hw,t.trans (branch f _)⟩

def raw (seven : Bool) := Block.total (load i) seven (Block.finiteKernel (load i) seven) (curve i)

def canonical : ModelRow i :=
  assembled i (raw i) (seamCost i) (fun p h => by rw [seamCost,dif_pos h])
    (fun p h => ⟨Block.finiteKernel (load i) (aliasSide p),
      Block.finiteReady _ _ _ (targets p _ h (fun t => of_decide_eq_true t)),le_rfl⟩)

def canonicalAmount := modelAmount i (canonical i)
theorem canonicalPrices :
    ∀ j ∈ RootGame.AllRows.range13, ∃ r : ModelRow j, modelAmount j r ≤ canonicalAmount j :=
  fun j _ => ⟨canonical j,le_rfl⟩
#print axioms canonicalPrices
end
end Short2755.Primary.Trio.Track.Both
