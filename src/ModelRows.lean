import StageRealization
import CappedFinish
import ShiftRows
namespace Short2755.Primary.Trio.Track.Both
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
variable (i : Fin 31)

structure ModelRow where
  seven : ℚ
  eight : ℚ
  wrap : ℚ
  nn : 0 ≤ seven
  order : seven ≤ eight
  wrapNN : 0 ≤ wrap
  capWrap : ∀ p (h : Trio.exceptional p), directCost i p h ≤ wrap
  models : ∀ p, ¬Trio.exceptional p → ∃ w : Block.Kernel,
    Block.realized p (aliasSide p) (load i) w ∧
    Block.total (load i) (aliasSide p) w (curve i) ≤
      if aliasSide p then seven else eight

theorem ordinaryPrice (hi : layer i = 0) (r : ModelRow i) (p : Phys) (h : ¬Trio.exceptional p) :
    FullGuard.tracePrice i p ≤ if aliasSide p then r.seven else r.eight := by
  obtain ⟨w,hw,hc⟩ := r.models p h
  exact (Block.realizationPays i p (aliasSide p) w hw
    (targets p _ h (fun t => of_decide_eq_true t)) hi (curve i) (curveNN i)).trans hc

def fromModel (hi : layer i = 0) (r : ModelRow i) : FullGuard.Prices i where
  seven := r.seven
  eight := r.eight
  wrap := r.wrap
  nonneg := r.nn
  ordered := r.order
  wrapNN := r.wrapNN
  exception p h := (directCap i p hi h).trans (r.capWrap p h)
  inside p h k := by simpa [aliasSide,k] using ordinaryPrice i hi r p h
  outsideSeam p h k := by simpa [aliasSide,k] using ordinaryPrice i hi r p h

def modelAmount (r : ModelRow i) :=
  Cells.weight Windows.G i * ActiveCert.size i *
    ((2034/2048)*(r.seven+3/2048*r.wrap) + (14/2048)*(r.eight+3/2048*r.wrap))

theorem modelPrices {d : Fin 31 → ℚ}
    (rows : ∀ j ∈ RootGame.AllRows.range13, ∃ r : ModelRow j, modelAmount j r ≤ d j) :
    ∀ j ∈ RootGame.AllRows.range13, ∃ r : FullGuard.Prices j, FullGuard.diagonal j r ≤ d j := by
  intro j hj
  obtain ⟨r,t⟩ := rows j hj
  exact ⟨fromModel j (RootGame.AllRows.range13width j hj).1 r,t⟩

#print axioms modelPrices
end
end Short2755.Primary.Trio.Track.Both
