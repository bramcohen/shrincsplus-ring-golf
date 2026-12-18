import RecoverStep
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

theorem allPrices (z : Row → ℚ) (hz : compatible z)
    (hp : both tightG price + z tightG ≤ 10704/10^6) (w : Row) (hw : w ∈ tightTable) :
    both w price + z w ≤ cap w := by
  obtain ⟨r,h⟩ := coverage w hw
  have nn (x : ℚ) (_ : 0 ≤ x) : 0 ≤ price x := by
    have hd := (repricing .equal).1
    exact add_nonneg (sub_nonneg.mpr (min_le_left _ _)) (div_nonneg (sq_nonneg _) (by positivity))
  apply (add_le_add (AllRows.compare h price nn) (hz w r h)).trans
  rw [←mul_add]
  exact (mul_le_mul_of_nonneg_left hp (zero_le_one.trans (ratios w r h).1)).trans (projectCap w r h)

theorem finish (q : ℕ) (lo : 761376 ≤ q) (hi : q ≤ 2^127) (p : ℚ)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (hz : compatible z) (hm : envelope z ≤ 1)
    (hp : both tightG price + z tightG ≤ 10704/10^6)
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      ∃ (K I : Type) (_fk : Fintype K) (_fi : Fintype I)
        (ν : Law K) (bad : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (bad k))
        (a : Trial I q) (π : I → K × Sample P) (other b : I → ℚ),
        Assemble.scanMarginal (CountCert.scans ν bad F o) w a.tape.toLaw π ∧
        Assemble.Remaining a p w (z w) (Assemble.pull (score (layout ν bad)) π) other b) :
    p ≤ q * (Gain.aim/2^127) := by
  obtain ⟨w,hw,l,h⟩ := tightCovered q lo hi
  obtain ⟨K,I,fk,fi,ν,bad,F,o,a,π,other,b,m,r⟩ := game w hw l h
  obtain ⟨L,i⟩ := Assemble.fromBatch (CountCert.scans ν bad F o) hw a π m other b r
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

#print axioms finish
end
end Short2755.Primary.RootGame.Recover
