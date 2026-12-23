import WholeFinish
import RecoverFinishProcess
namespace Short2755.Primary.RootGame.CellChoice
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track Focus
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

/-! UNTESTED. `CellChoice.finish` (WholeFinish) with the game over any count-certificate process `B`, for
instance `CountCert.scansAt m`, through `Recover.finishProcess`; every other hypothesis is unchanged. This is
an interface statement, not a completed security proof. -/

theorem finishProcess (o : Order)
    (q : ℕ) (lo : 761376 ≤ q) (hi : q ≤ 2^127) (p : ℚ)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (hz : compatible z) (hm : envelope z ≤ 1)
    (hp : ledger pulseAmount (trimmedCap o) z ≤ 10704/10^6)
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      ∃ (K I : Type) (_fk : Fintype K) (_fi : Fintype I)
        (ν : Law K) (bad : K → Bad) (B : CountCert.Process (layout ν bad))
        (a : Trial I q) (π : I → K × Sample P) (other b : I → ℚ),
        Assemble.scanMarginal B w a.tape.toLaw π ∧
        Assemble.Remaining a p w (z w) (Assemble.pull (score (layout ν bad)) π) other b) :
    p ≤ q * (Gain.aim/2^127) := by
  exact Recover.finishProcess q lo hi p z pos hz hm ((swept z o).trans hp) game

#print axioms finishProcess
end
end Short2755.Primary.RootGame.CellChoice
