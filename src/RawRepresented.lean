import KeyActual
import SmallFinish
namespace Short2755.Primary.RootGame.CellChoice
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

open KeyPrior Distinct ShrincsGolfCandidate.CodeW Placement.Decode

theorem represented_of_raw {K I : Type} [Fintype K] [Fintype I] (ν : Law K) (F : K → Frozen)
    (hp : 0 < ν.ev (gate F)) (w : Row) {α : Law I} {π : I → State K w}
    (h : Assemble.projects α (prior ν (Draws w)) π)
    {q : ℕ} (a : Trial I q) (same : a.tape.toLaw = successful ν F hp w h)
    (p : ℚ) (z : Row → ℚ) (other b : I → ℚ)
    (r : Assemble.Remaining a p w (z w)
      (Assemble.pull (score (layout (accepted ν F hp) (masks ν F hp)))
        (fun i => readout F w (π i))) other b)
    (c : FactorialCount a.tape.toLaw q) (counts : a.count.n = c.n) :
    represented q p z w := by
  refine ⟨K,I,inferInstance,inferInstance,accepted ν F hp,masks ν F hp,frozen ν F hp,
    ordinary ν F hp,a,fun i => readout F w (π i),other,b,?_,r,c,counts⟩
  rw [same]
  exact actualProjection ν F hp w h
#print axioms represented_of_raw
end
end Short2755.Primary.RootGame.CellChoice
