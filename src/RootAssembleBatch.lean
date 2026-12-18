import RootAssembleDirect
import RootCountTilt
namespace Short2755.Primary.RootGame.Assemble
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 15000
variable {I K : Type} [Fintype I] [Fintype K]
variable {ν : Law K} {bad : K → Bad} {q : ℕ} {p z : ℚ} {w : Row}

-- The projection keeps only the key and the ordered payloads used in the score.
-- No assumption on how success weights vary between keys.
def scanMarginal (B : CountCert.Process (layout ν bad)) (w : Row)
    (μ : Law I) (π : I → K × Sample P) :=
  ∀ f : K × Sample P → ℚ, μ.ev (fun i => f (π i)) =
    CountCert.run B w f / CountCert.run B w (fun _ => 1)

theorem fromBatch (B : CountCert.Process (layout ν bad)) (hw : w ∈ tightTable)
    (a : Trial I q) (π : I → K × Sample P) (m : scanMarginal B w a.tape.toLaw π)
    (other b : I → ℚ) (h : Remaining a p w z (pull (score (layout ν bad)) π) other b) :
    ∃ L : Distinct.Layout P K, Inputs L a p w z (pull (score (layout ν bad)) π) other b := by
  have nn : 0 ≤ (layout ν bad).ν.ev (CountCert.Prob B w) :=
    sum_nonneg fun k _ => mul_nonneg (ν.pos k) (pow_nonneg (B.ok k).1 _)
  have hp : 0 < (layout ν bad).ν.ev (CountCert.Prob B w) := by
    apply lt_of_le_of_ne nn
    intro e
    have v := m (fun _ => 1)
    rw [RootGame.const,CountCert.probability,←e] at v
    norm_num at v
  let L := CountCert.updated B w hp
  have pr : projects a.tape.toLaw (model L w) π :=
    fun f => (m f).trans (CountCert.conditioned B w hp f)
  exact ⟨L,supply pr (nonnegative L) (CountCert.counts L w hw)
    (clipped L w) (raw L w) h⟩

theorem batchFinish (strict : Bool) (q : ℕ) (lo : 761376 ≤ q) (hi : q ≤ 2^127) (p : ℚ)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (num : ∀ w ∈ tightTable, direct strict w (z w))
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      ∃ (K I : Type) (_fk : Fintype K) (_fi : Fintype I)
        (ν : Law K) (bad : K → Bad) (B : CountCert.Process (layout ν bad))
        (a : Trial I q) (π : I → K × Sample P) (other b : I → ℚ),
        scanMarginal B w a.tape.toLaw π ∧
        Remaining a p w (z w) (pull (score (layout ν bad)) π) other b) :
    p ≤ q * (Gain.goal strict/2^127) := by
  obtain ⟨w,hw,l,h⟩ := tightCovered q lo hi
  obtain ⟨K,I,fk,fi,ν,bad,B,a,π,other,b,m,r⟩ := game w hw l h
  obtain ⟨L,i⟩ := fromBatch B hw a π m other b r
  have limit : Gain.limitAt strict w ≤ Flex.budget w := by
    cases strict
    · exact le_rfl
    · exact (Gain.validRows w hw).1
  have n := num w hw
  have pay := n.2
  have link' := link (pos w hw) (exactWitness hw (pos w hw) ⟨n.1,pay.trans limit⟩ i)
  apply Gain.step hw l h strict link'
  · exact RootInactive.within w hw _ (pos w hw) n.1 (pay.trans limit)
  · simp only [Flex.payAll,Shared.payAll,RootInactive.pooled,Raw.norm,normScalar,normSquare]
    rw [RootInactive.eqCost] at pay
    exact (add_right_comm _ _ _).le.trans pay
#print axioms batchFinish
end
end Short2755.Primary.RootGame.Assemble
