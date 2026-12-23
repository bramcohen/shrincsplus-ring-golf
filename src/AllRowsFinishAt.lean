import AllRowsExtendAt
import RootAssembleScanAt
namespace Short2755.Primary.RootGame.AllRows
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit FitsCert
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open Grid.Join.CoverageSplit.RootInactive (both)
open Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert (three cell)
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000

/-! UNTESTED. `AllRows.finish` at fuel n+1: the game supplies trials over `StateAt K (n+1) w × I` whose tape law is
the extended success posterior `successfulAt`, and `Assemble.scanFinishAt (n+1)` with `extendedAt` closes it.
`Targets` and `Remaining` are as in `finish`. -/

/-- UNTESTED. Finish at fuel n+1. -/
theorem finishAt (n : ℕ) (q : ℕ) (lo : 761376 ≤ q) (hi : q ≤ 2^127) (p : ℚ)
    (z : Row → ℚ) (h : Targets z)
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      ∃ (K I : Type) (_fk : Fintype K) (_fi : Fintype I)
        (ν : Law K) (bad : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (bad k))
        (κ : StateAt K (n+1) w → Law I) (a : Trial (StateAt K (n+1) w × I) q)
        (other b : StateAt K (n+1) w × I → ℚ),
        a.tape.toLaw = Assemble.extend (successfulAt ν bad F o w n) κ ∧
        Assemble.Remaining a p w (z w) (Assemble.pull (score (layout ν bad)) (projectAt F w (n+1))) other b) :
    p ≤ q * (Gain.goal true/2^127) := by
  apply Assemble.scanFinishAt (n+1) true q lo hi p z h.pos h.num
  intro w hw l u
  obtain ⟨K,I,fk,fi,ν,bad,F,o,κ,a,other,b,e,r⟩ := game w hw l u
  refine ⟨K,StateAt K (n+1) w × I,fk,inferInstance,ν,bad,F,o,a,projectAt F w (n+1),other,b,?_,r⟩
  rw [e]
  exact extendedAt ν bad F o w n κ

#print axioms finishAt
end
end Short2755.Primary.RootGame.AllRows
