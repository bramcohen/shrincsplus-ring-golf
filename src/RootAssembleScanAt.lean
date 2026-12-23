import RootAssembleScan
import RootCountScanAt
namespace Short2755.Primary.RootGame.Assemble
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit FitsCert
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000


/-! UNTESTED. `scanFinish` for the scan process at any fuel `m`: the game supplies the scan marginal of
`CountCert.scansAt m` instead of `CountCert.scans`, and `batchFinish` closes it unchanged. -/

/-- UNTESTED. Finish from scan marginals at fuel `m`. -/
theorem scanFinishAt (m : ℕ) (strict : Bool) (q : ℕ) (lo : 761376 ≤ q) (hi : q ≤ 2^127) (p : ℚ)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (num : ∀ w ∈ tightTable, direct strict w (z w))
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      ∃ (K I : Type) (_fk : Fintype K) (_fi : Fintype I)
        (ν : Law K) (bad : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (bad k))
        (a : Trial I q) (π : I → K × Sample P) (other b : I → ℚ),
        scanMarginal (CountCert.scansAt ν bad F o m) w a.tape.toLaw π ∧
        Remaining a p w (z w) (pull (score (layout ν bad)) π) other b) :
    p ≤ q * (Gain.goal strict/2^127) := by
  apply batchFinish strict q lo hi p z pos num
  intro w hw l h
  obtain ⟨K,I,fk,fi,ν,bad,F,o,a,π,other,b,hm,r⟩ := game w hw l h
  exact ⟨K,I,fk,fi,ν,bad,CountCert.scansAt ν bad F o m,a,π,other,b,hm,r⟩
#print axioms scanFinishAt
end
end Short2755.Primary.RootGame.Assemble
