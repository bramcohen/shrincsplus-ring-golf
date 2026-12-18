import ModelRows
import TrioJointFinish
namespace Short2755.Primary.RootGame.Recover
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

structure SiblingInputs : Prop where
  u : SiblingTotals 6 31122398 6047846323
  v : SiblingTotals 7 56690458 10687364659
  w : SiblingTotals 8 101305099 18520534825

theorem jointFromSiblings (s : SiblingInputs) : FullGuard.JointInputs :=
  finalInputs s.u s.v s.w
    (TrioCross.Window.Early.earlyClosed 6 (by decide) (by decide))
    (TrioCross.Window.Early.earlyClosed 7 (by decide) (by decide))
    (TrioCross.Window.Early.earlyClosed 8 (by decide) (by decide))

theorem finishModel
    (s : SiblingInputs) (q : ℕ) (lo : 761376 ≤ q) (hi : q ≤ 2^127) (p : ℚ)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (hz : compatible z) (hm : envelope z ≤ 1)
    (d : Fin 31 → ℚ)
    (priced : ∀ i ∈ range13, ∃ r : ModelRow i, modelAmount i r ≤ d i)
    (budget : outside range13 z + (∑ i ∈ range13, d i) +
      FullGuard.revisedCross +
      (∑ i ∈ range13, FullGuard.cappedLedger i) ≤ 10704/10^6)
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      ∃ (K I : Type) (_fk : Fintype K) (_fi : Fintype I)
        (ν : Law K) (bad : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (bad k))
        (a : Trial I q) (π : I → K × Sample P) (other b : I → ℚ),
        Assemble.scanMarginal (CountCert.scans ν bad F o) w a.tape.toLaw π ∧
        Assemble.Remaining a p w (z w) (Assemble.pull (score (layout ν bad)) π) other b) :
    p ≤ q * (Gain.aim/2^127) := by
  exact finishCapped FullGuard.revisedCross (FullGuard.replaceThree (jointFromSiblings s))
    q lo hi p z pos hz hm d (modelPrices priced) budget game

#print axioms jointFromSiblings
#print axioms finishModel
end
end Short2755.Primary.RootGame.Recover
