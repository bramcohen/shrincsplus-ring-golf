import RootAssembleModel
import RootCountModel
namespace Short2755.Primary.RootGame.Assemble
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000

theorem finish (strict : Bool) (q : ℕ) (lo : 761376 ≤ q) (hi : q ≤ 2^127) (p : ℚ)
    (plan : Row → Ledger.Combined.Plan) (z : Row → ℚ)
    (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (num : ∀ w ∈ tightTable, Gain.test strict w (plan w) (z w))
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      ∃ (K I : Type) (_fk : Fintype K) (_fi : Fintype I)
        (ν : Law K) (bad : K → Bad) (κ : K × Sample P → Law I)
        (a : Trial (State K I) q) (other b : State K I → ℚ),
        Replay ν bad κ a p w (z w) other b) :
    p ≤ q * (Gain.goal strict/2^127) := by
  apply Gain.finishAt strict q lo hi p plan z pos num
  intro w hw l h
  obtain ⟨K,I,fk,fi,ν,bad,κ,a,other,b,g⟩ := game w hw l h
  exact ⟨State K I,P,K,inferInstance,inferInstance,fk,inferInstance,layout ν bad,
    a,observed ν bad,other,b,g.items (CountCert.counts _ w hw)⟩
#print axioms finish
end
end Short2755.Primary.RootGame.Assemble
