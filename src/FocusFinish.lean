import FocusStep
import FocusCompare
namespace Short2755.Primary.RootGame.Focus
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

theorem prices (z : Row → ℚ) (d : Fin 31 → ℚ)
    (priced : ∀ i ∈ range13, ∃ r : FullGuard.Prices i, FullGuard.diagonal i r ≤ d i)
    (hp : outside range13 z + (∑ i ∈ range13, d i) + FullGuard.pulseCross +
      (∑ i ∈ range13, FullGuard.cappedLedger i) ≤ pool) :
    both tightG price + z tightG ≤ pool := by
  have est := sum_le_sum (s:=range13) (fun i hi => FullGuard.improved i (range13width i hi).1)
  rw [sum_add_distrib,sum_add_distrib] at est
  simp_rw [FullGuard.exactInteractions] at est
  apply le_trans _ hp
  have alg (x y a b c u v t : ℚ) (e : y ≤ a+b+c) (h : a≤u) (i : b≤v) (j : c≤t) :
      x ≤ x-y+u+v+t := by linarith
  refine alg _ _ _ _ _ _ _ _ est ?_ FullGuard.pulseInteractions
    (sum_le_sum fun i _ => (FullGuard.sandwich i).1)
  apply sum_le_sum
  intro i hi
  obtain ⟨r, bound⟩ := priced i hi
  exact (FullGuard.fromTraces i (range13width i hi).1 r.nonneg r.ordered r.wrapNN
    r.exception r.inside r.outsideSeam).trans bound

theorem finishPulse
    (q : ℕ) (lo : 761376 ≤ q) (hi : q ≤ 2^127) (p : ℚ)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (hz : compatible z) (hm : envelope z ≤ 1)
    (out : outside range13 z ≤ restCap)
    (hp : outside range13 z + (∑ i ∈ range13, pulseAmount i) +
      FullGuard.pulseCross +
      (∑ i ∈ range13, FullGuard.cappedLedger i) ≤ pool)
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      ∃ (K I : Type) (_fk : Fintype K) (_fi : Fintype I)
        (ν : Law K) (bad : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (bad k))
        (a : Trial I q) (π : I → K × Sample P) (other b : I → ℚ),
        Assemble.scanMarginal (CountCert.scans ν bad F o) w a.tape.toLaw π ∧
        Assemble.Remaining a p w (z w) (Assemble.pull (score (layout ν bad)) π) other b) :
    p ≤ q * (targetRate/2^127) := by
  obtain ⟨w,hw,l,h⟩ := tightCovered q lo hi
  obtain ⟨K,I,fk,fi,ν,bad,F,o,a,π,other,b,m,r⟩ := game w hw l h
  obtain ⟨L,i⟩ := Assemble.fromBatch (CountCert.scans ν bad F o) hw a π m other b r
  have n := means z hm w hw
  have pay := allPrices z hz (prices z pulseAmount (modelPrices pulsePrices) hp) out w hw
  have old := pay.trans (valid w hw).1
  have link' := link (pos w hw) (Assemble.exactWitness hw (pos w hw) ⟨n,old⟩ i)
  apply step hw l h link'
  · exact RootInactive.within w hw _ (pos w hw) n old
  · simp only [Flex.payAll,Shared.payAll,RootInactive.pooled,Raw.norm,normScalar,normSquare]
    rw [RootInactive.eqCost] at pay
    exact (add_right_comm _ _ _).le.trans pay

#print axioms finishPulse
end
end Short2755.Primary.RootGame.Focus
