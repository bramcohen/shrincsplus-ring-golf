import FlowFixed
import ReserveCompare
import ReserveStep
namespace Short2755.Primary.RootGame.CellChoice
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track Reserve
open Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert (cell)
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000


def tenPrice (z : Row → ℚ) :=
  outside range13 z + ∑ i ∈ FullGuard.others, min (ceiling i) (splitCost edgeAmount i)

theorem tenBound (z : Row → ℚ) : outside Reserve.trio z ≤ tenPrice z := by
  have e : range13 = FullGuard.others ∪ Reserve.trio := by decide +kernel
  have d : Disjoint FullGuard.others Reserve.trio := by decide +kernel
  have sub : FullGuard.others ⊆ range13 :=
    (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  have h : (∑ i ∈ FullGuard.others, cell i price) ≤
      ∑ i ∈ FullGuard.others, min (ceiling i) (splitCost edgeAmount i) :=
    sum_le_sum fun i hi => le_min (whole i) (edgePaid i (sub hi))
  unfold tenPrice AllRows.outside
  rw [e,sum_union d]
  linarith only [h]

theorem pricedFinish
    (q : ℕ) (lo : 761376 ≤ q) (hi : q ≤ 2^127) (p : ℚ)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (hm : envelope z ≤ 1)
    (prices : ∀ w ∈ tightTable, both w price + z w ≤ Reserve.budget w)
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
  have pay := prices w hw
  have old := pay.trans (Reserve.valid w hw).1
  have link' := link (pos w hw) (Assemble.exactWitness hw (pos w hw) ⟨n,old⟩ i)
  apply Reserve.step hw l h link'
  · exact RootInactive.within w hw _ (pos w hw) n old
  · simp only [Flex.payAll,Shared.payAll,RootInactive.pooled,Raw.norm,normScalar,normSquare]
    rw [RootInactive.eqCost] at pay
    exact (add_right_comm _ _ _).le.trans pay

theorem reserveFinish
    (q : ℕ) (lo : 761376 ≤ q) (hi : q ≤ 2^127) (p : ℚ)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (hz : compatible z) (hm : envelope z ≤ 1)
    (out : outside range13 z ≤ restCap)
    (hp : amount48 z ≤ Reserve.pool)
    (tilt : amount48 z + trade*(tenPrice z-sideCap) ≤ Reserve.pool)
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      ∃ (K I : Type) (_fk : Fintype K) (_fi : Fintype I)
        (ν : Law K) (bad : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (bad k))
        (a : Trial I q) (π : I → K × Sample P) (other b : I → ℚ),
        Assemble.scanMarginal (CountCert.scans ν bad F o) w a.tape.toLaw π ∧
        Assemble.Remaining a p w (z w) (Assemble.pull (score (layout ν bad)) π) other b) :
    p ≤ q * (targetRate/2^127) := by
  have total := (edgeWhole z).trans (ledger48 z)
  have tilt' := (add_le_add total (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (tenBound z) sideCap) (by norm_num [trade] : 0 ≤ trade))).trans tilt
  exact pricedFinish q lo hi p z pos hm (Reserve.allPrices z hz (total.trans hp) out tilt') game

#print axioms reserveFinish
end
end Short2755.Primary.RootGame.CellChoice
