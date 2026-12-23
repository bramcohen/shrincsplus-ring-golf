import RecoverFinish
namespace Short2755.Primary.RootGame.Recover
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

/-! UNTESTED. `Recover.finish` with the game supplying the scan marginal of any count-certificate process `B`
(for instance `CountCert.scansAt m`) instead of `CountCert.scans`; all numerical hypotheses and the proof are
unchanged, since the process is only passed to the generic `Assemble.fromBatch`. -/

theorem finishProcess (q : ℕ) (lo : 761376 ≤ q) (hi : q ≤ 2^127) (p : ℚ)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (hz : compatible z) (hm : envelope z ≤ 1)
    (hp : both tightG price + z tightG ≤ 10704/10^6)
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      ∃ (K I : Type) (_fk : Fintype K) (_fi : Fintype I)
        (ν : Law K) (bad : K → Bad) (B : CountCert.Process (layout ν bad))
        (a : Trial I q) (π : I → K × Sample P) (other b : I → ℚ),
        Assemble.scanMarginal B w a.tape.toLaw π ∧
        Assemble.Remaining a p w (z w) (Assemble.pull (score (layout ν bad)) π) other b) :
    p ≤ q * (Gain.aim/2^127) := by
  obtain ⟨w,hw,l,h⟩ := tightCovered q lo hi
  obtain ⟨K,I,fk,fi,ν,bad,B,a,π,other,b,m,r⟩ := game w hw l h
  obtain ⟨L,i⟩ := Assemble.fromBatch B hw a π m other b r
  have n := means z hm w hw
  have pay := allPrices z hz hp w hw
  have old := pay.trans (numbers w hw).2.1
  have link' := link (pos w hw) (Assemble.exactWitness hw (pos w hw) ⟨n,old⟩ i)
  apply step hw l h link'
  · exact RootInactive.within w hw _ (pos w hw) n old
  · simp only [Flex.payAll,Shared.payAll,RootInactive.pooled,Raw.norm,normScalar,normSquare]
    rw [RootInactive.eqCost] at pay
    exact (add_right_comm _ _ _).le.trans pay
  · exact improve hw (pos w hw) n pay i

#print axioms finishProcess
end
end Short2755.Primary.RootGame.Recover
