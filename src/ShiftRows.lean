import FinitePrices
import LocalLane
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
structure ShiftData where
  kernel : Bool → Block.Kernel
  seven : ℚ
  eight : ℚ
  wrap : ℚ
  nn : 0 ≤ seven
  order : seven ≤ eight
  wrapNN : 0 ≤ wrap
  capSeven : Block.total (load i) true (kernel true) (curve i) ≤ seven
  capEight : Block.total (load i) false (kernel false) (curve i) ≤ eight
  capWrap : ∀ p (h : Trio.exceptional p), directCost i p h ≤ wrap
  stages : ∀ p, ¬Trio.exceptional p → ∀ l ∈ Block.lanes i p, ∀ d,
    Block.chargesStage i p (aliasSide p) (kernel (aliasSide p)) l d

def fromShifts (hi : layer i = 0) (r : ShiftData i) : FullGuard.Prices i :=
  finitePrices i hi r.kernel r.nn r.order r.wrapNN
    (fun p h l hl => Block.laneLocal i p (aliasSide p) (r.kernel (aliasSide p)) l
      (curve i) hi (curveNN i) (r.stages p h l hl))
    r.capWrap r.capEight r.capSeven

def amountFromShifts (r : ShiftData i) :=
  Cells.weight Windows.G i * ActiveCert.size i *
    ((2034/2048)*(r.seven+3/2048*r.wrap) + (14/2048)*(r.eight+3/2048*r.wrap))

theorem pricesFromShifts {d : Fin 31 → ℚ}
    (rows : ∀ j ∈ RootGame.AllRows.range13, ∃ r : ShiftData j,
      amountFromShifts j r ≤ d j) :
    ∀ j ∈ RootGame.AllRows.range13, ∃ r : FullGuard.Prices j, FullGuard.diagonal j r ≤ d j := by
  intro j hj
  obtain ⟨r,t⟩ := rows j hj
  exact ⟨fromShifts j (RootGame.AllRows.range13width j hj).1 r,t⟩
#print axioms pricesFromShifts
end
end Short2755.Primary.Trio.Track.Both
