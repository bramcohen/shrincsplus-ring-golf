import KeyBatch
namespace Short2755.Primary.RootGame.AllRows.KeyPrior
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 5000

variable {K I : Type} [Fintype K] [Fintype I] (ν : Law K) (F : K → Frozen)
    (hp : 0 < ν.ev (gate F)) (w : Row) {α : Law I} {π : I → State K w}
    (h : Assemble.projects α (prior ν (Draws w)) π)


theorem validSupport (i : I) (hi : (successful ν F hp w h).wt i ≠ 0) :
    good F (π i).1 ∧ event F w (π i) = 1 := by
  have ok : good F (π i).1 := by
    by_contra m
    exact hi (by simp only [successful,rawSuccess,restricted,CountCert.posterior,gate,if_neg m,
      mul_zero,zero_div,zero_mul])
  have e : outcome (frozen ν F hp) w (π i) = outcome F w (π i) := by
    simp only [outcome,frozen,keep,if_pos ok]
  refine ⟨ok,?_⟩
  cases z : outcome F w (π i) with
  | none =>
    exact False.elim (hi (by simp only [successful,rawSuccess,CountCert.posterior,event,e,z,pay,
      mul_zero,zero_div]))
  | some _ => simp only [event,z,pay]

theorem actualProjection :
    Assemble.scanMarginal
      (CountCert.scans (accepted ν F hp) (masks ν F hp) (frozen ν F hp) (ordinary ν F hp))
      w (successful ν F hp w h) (fun i => readout F w (π i)) := by
  intro g
  apply Eq.trans _ (projection ν F hp w h g)
  rw [Law.ev,Law.ev]
  apply sum_congr rfl
  intro i _
  by_cases z : (successful ν F hp w h).wt i = 0
  · simp only [z,zero_mul]
  · have ok := (validSupport ν F hp w h i z).1
    simp only [readout,outcome,frozen,keep,if_pos ok]

#print axioms actualProjection
end
end Short2755.Primary.RootGame.AllRows.KeyPrior
