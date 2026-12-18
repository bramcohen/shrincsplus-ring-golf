import RetryBatch
namespace Short2755.Primary.RootGame.AllRows
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000
set_option exponentiation.threshold 5000

variable {I S : Type} [Fintype I] [Fintype S]

-- Conditioning commutes with a projection when the event depends only on that projection.
theorem conditionedProjection {α : Law I} {μ : Law S} {π : I → S}
    (h : Assemble.projects α μ π) (e : S → ℚ) (hn : ∀ s, 0 ≤ e s) (hp : 0 < μ.ev e) :
    Assemble.projects
      (CountCert.posterior α (fun i => e (π i)) (fun i => hn _) (by rw [h e]; exact hp))
      (CountCert.posterior μ e hn hp) π := by
  intro f
  rw [CountCert.posteriorEv,CountCert.posteriorEv,h e,h (fun s => e s * f s)]

theorem payFailure (α : Law I) (e g : I → ℚ) (hn : ∀ i, 0 ≤ e i)
    (hu : ∀ i, e i ≤ 1) (hp : 0 < α.ev e) (lo : ∀ i, 0 ≤ g i) (hi : ∀ i, g i ≤ 1) :
    α.ev g ≤ (CountCert.posterior α e hn hp).ev g + (1-α.ev e) := by
  have z : α.ev e ≤ 1 := (RootGame.mono α hu).trans_eq (RootGame.const α 1)
  have a : 0 ≤ α.ev (fun i => e i * g i) :=
    sum_nonneg fun i _ => mul_nonneg (α.pos i) (mul_nonneg (hn i) (lo i))
  have t := RootGame.mono α (fun i =>
    show g i ≤ e i * g i + (1-e i) by nlinarith only [mul_nonneg (sub_nonneg.mpr (hu i)) (sub_nonneg.mpr (hi i))])
  rw [RootGame.add,RootGame.sub,RootGame.const] at t
  rw [CountCert.posteriorEv]
  exact t.trans (add_le_add ((le_div_iff₀ hp).mpr (mul_le_of_le_one_right a z)) le_rfl)

variable {K : Type} [Fintype K] {ν : Law K} {bad : K → Bad} {F : K → Frozen}
    {w : Row} {α : Law I} {π : I → State K w}

def rawSuccess (o : ∀ k, Ordinary (F k) (bad k))
    (h : Assemble.projects α (prior ν (Draws w)) π) :=
  CountCert.posterior α (fun i => event F w (π i)) (fun i => nn F w _)
    (by rw [h (event F w)]; exact positive ν bad F o w)

theorem rawMarginal (o : ∀ k, Ordinary (F k) (bad k))
    (h : Assemble.projects α (prior ν (Draws w)) π) :
    Assemble.scanMarginal (CountCert.scans ν bad F o) w (rawSuccess o h)
      (fun i => readout F w (π i)) := by
  intro g
  exact (conditionedProjection h (event F w) (nn F w) (positive ν bad F o w)
    (fun s => g (readout F w s))).trans (marginal ν bad F o w g)

theorem rawLoss (o : ∀ k, Ordinary (F k) (bad k))
    (h : Assemble.projects α (prior ν (Draws w)) π) (hw : w ∈ tightTable)
    (g : I → ℚ) (lo : ∀ i, 0 ≤ g i) (hi : ∀ i, g i ≤ 1) :
    α.ev g ≤ (rawSuccess o h).ev g + 1/2^348 := by
  have p := positive ν bad F o w
  have b := batchFailure ν bad F o w hw
  rw [←h (event F w)] at p b
  have u (i : I) : event F w (π i) ≤ 1 := by
    unfold event
    cases outcome F w (π i) <;> simp [pay]
  exact (payFailure α _ g (fun i => nn F w (π i)) u p lo hi).trans (add_le_add le_rfl b)

#print axioms rawMarginal
#print axioms rawLoss
end
end Short2755.Primary.RootGame.AllRows
