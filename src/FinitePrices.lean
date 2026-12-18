import WrapDirect
import BlockDP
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
theorem curveNN (n j : ℕ) : 0 ≤ curve i n j :=
  (gridOrder (meanNN n) (scaleNN i n) []).1 j
def pathCeiling (w : Block.Kernel) (x : Phys) (seven : Bool) :=
  ∀ l ∈ Block.lanes i x, Block.groupedBill i x (curve i) seven l ≤
    Block.charge (load i) seven w (curve i) l

theorem payPath (w : Block.Kernel) (x : Phys) (seven : Bool)
    (t : ordinaryTarget x seven) (h : pathCeiling i w x seven) :
    FullGuard.tracePrice i x ≤ Block.total (load i) seven w (curve i) :=
  Block.transfer seven w (curve i) i x t (curveNN i) h

def finitePrices (hi : layer i = 0) (w : Bool → Block.Kernel) {a b c : ℚ}
    (ha : 0 ≤ a) (hac : a ≤ c) (hb : 0 ≤ b)
    (routes : ∀ p, ¬Trio.exceptional p → pathCeiling i (w (aliasSide p)) p (aliasSide p))
    (wrap : ∀ p (h : Trio.exceptional p), directCost i p h ≤ b)
    (eight : Block.total (load i) false (w false) (curve i) ≤ c)
    (seven : Block.total (load i) true (w true) (curve i) ≤ a) :
    FullGuard.Prices i where
  seven := a
  eight := c
  wrap := b
  nonneg := ha
  ordered := hac
  wrapNN := hb
  exception p h := (directCap i p hi h).trans (wrap p h)
  inside p h k := (payPath i (w (aliasSide p)) p (aliasSide p)
    (targets p _ h (fun t => of_decide_eq_true t)) (routes p h)).trans
      (by simpa [aliasSide,k] using eight)
  outsideSeam p h k := (payPath i (w (aliasSide p)) p (aliasSide p)
    (targets p _ h (fun t => of_decide_eq_true t)) (routes p h)).trans
      (by simpa [aliasSide,k] using seven)
#print axioms finitePrices
end
end Short2755.Primary.Trio.Track.Both
