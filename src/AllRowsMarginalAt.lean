import AllRowsRunAt
namespace Short2755.Primary.RootGame.AllRows
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000
set_option exponentiation.threshold 5000
variable {K : Type} [Fintype K]
variable (ν : Law K) (bad : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (bad k)) (w : Row)

/-! UNTESTED. The normalized success law of `AllRows` at fuel n+1: positive success mass, nonnegative event,
the posterior `successfulAt` and its scan marginal against `CountCert.scansAt (n+1)`, as `positive`, `nn`,
`successful` and `marginal` do at fuel 2^26. -/

include o in
/-- UNTESTED. Positive success mass at fuel n+1. -/
theorem positiveFuel (n : ℕ) : 0 < (prior ν (DrawsAt (n+1) w)).ev (eventAt F w (n+1)) := by
  rw [massAt ν bad F o w (n+1),CountCert.probability]
  exact CountCert.positiveAt ν bad F o n w

omit [Fintype K] in
/-- UNTESTED. The event at fuel m is nonnegative. -/
theorem nnAt (m : ℕ) (s : StateAt K m w) : 0 ≤ eventAt F w m s := by
  unfold eventAt
  cases outcomeAt F w m s <;> simp [pay]

/-- UNTESTED. The success posterior at fuel n+1. -/
def successfulAt (n : ℕ) := CountCert.posterior (prior ν (DrawsAt (n+1) w)) (eventAt F w (n+1))
  (nnAt F w (n+1)) (positiveFuel ν bad F o w n)

/-- UNTESTED. Its scan marginal at fuel n+1. -/
theorem marginalAt (n : ℕ) : Assemble.scanMarginal (CountCert.scansAt ν bad F o (n+1)) w
    (successfulAt ν bad F o w n) (readoutAt F w (n+1)) := by
  intro g
  rw [successfulAt,CountCert.posteriorEv,unconditionedAt ν bad F o w (n+1),massAt ν bad F o w (n+1)]

/-- UNTESTED. The normalized success expectation of a readout at fuel n+1 is the expectation under the updated
`scansAt (n+1)` model. -/
theorem successfulAt_model (n : ℕ) (g : K × Sample P → ℚ) :
    (successfulAt ν bad F o w n).ev (fun s => g (readoutAt F w (n+1) s)) =
      (FitsCert.model (CountCert.updated (CountCert.scansAt ν bad F o (n+1)) w
        (CountCert.positiveAt ν bad F o n w)) w).ev g :=
  (marginalAt ν bad F o w n g).trans (CountCert.onSuccessAt ν bad F o n w g)

/-- UNTESTED. Under the success posterior at fuel n+1 the expected score sum of the readout is at most the
inactive-pool bound of a `tightTable` row, from `marginalAt` and `CountCert.scanCountsAt`. -/
theorem successfulAt_score (n : ℕ) (hw : w ∈ tightTable) (g : ℚ → ℚ) (hz : g 0 = 0)
    (hg : ∀ v, 0 ≤ v → 0 ≤ g v) :
    (successfulAt ν bad F o w n).ev (fun s => ∑ j, g (score (layout ν bad) j (readoutAt F w (n+1) s))) ≤
      RootInactive.both w g :=
  (marginalAt ν bad F o w n (fun i => ∑ j, g (score (layout ν bad) j i))).trans_le
    (CountCert.scanCountsAt ν bad F o n w hw g hz hg).2

#print axioms positiveFuel
#print axioms marginalAt
#print axioms successfulAt_model
#print axioms successfulAt_score
end
end Short2755.Primary.RootGame.AllRows
