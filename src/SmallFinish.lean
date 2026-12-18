import SmallStep
import ReserveFinish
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

-- Keep the first load table and all its score estimates, but charge the
-- count tail and the fixed residual at the shorter query interval.
def represented (q : ℕ) (p : ℚ) (z : Row → ℚ) (w : Row) :=
  ∃ (K I : Type) (_fk : Fintype K) (_fi : Fintype I)
    (ν : Law K) (bad : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (bad k))
    (a : Trial I q) (π : I → K × Sample P) (other b : I → ℚ),
    Assemble.scanMarginal (CountCert.scans ν bad F o) w a.tape.toLaw π ∧
    Assemble.Remaining a p w (z w) (Assemble.pull (score (layout ν bad)) π) other b ∧
    ∃ c : FactorialCount a.tape.toLaw q, a.count.n = c.n

theorem smallFinish (q : ℕ) (lo : 380688 ≤ q) (hi : q < 761376) (p : ℚ)
    (z : Row → ℚ) (pos : 0 ≤ z tightG) (hm : envelope z ≤ 1)
    (hp : both tightG price + z tightG ≤ Small.budget) (game : represented q p z tightG) :
    p ≤ q * (1/2^127) := by
  have hw : tightG ∈ tightTable := by simp [tightTable]
  obtain ⟨K,I,fk,fi,ν,bad,F,o,a,π,other,b,m,r,c,same⟩ := game
  obtain ⟨L,i⟩ := Assemble.fromBatch (CountCert.scans ν bad F o) hw a π m other b r
  have n := means z hm tightG hw
  have pay := hp
  have old := pay.trans Small.smallNumbers.1
  have link' := link pos (Assemble.exactWitness hw pos ⟨n,old⟩ i)
  apply Small.step lo (Nat.le_of_lt_succ hi) c same link'
  · exact RootInactive.within tightG hw _ pos n old
  · simp only [Flex.payAll,Shared.payAll,RootInactive.pooled,Raw.norm,normScalar,normSquare]
    rw [RootInactive.eqCost] at pay
    exact (add_right_comm _ _ _).le.trans pay

#print axioms smallFinish
end
end Short2755.Primary.RootGame.CellChoice
