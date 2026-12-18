import Alias29GuardSchedule
import Alias29PathBlock
namespace Short2755.Primary.RootGame.Alias29.Paths
open PhysicalRanks Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
variable {I J : Type} [Fintype I] [Fintype J] {μ : RateAudit.Law I}

structure Observation (μ : RateAudit.Law I) where
  k : ℕ
  n : ℕ
  x : Site
  p : Fin n → ℚ
  a : Saturate.Schedule p
  w : Fin k ⊕ Fin n → Site → ℚ
  b : ∀ h, Bounds x (w h) (PhysicalRanks.centered (Fin k) (Fin n) h)
    (PhysicalRanks.edge (Fin k) p h)
  out : I → Sample (Fin k ⊕ Fin n)
  marginal : ∀ f : Sample (Fin k ⊕ Fin n) → ℚ,
    μ.ev (fun i => f (out i)) = (suffixLaw b).ev f
def Observation.g (o : Observation μ) (i : I) := PhysicalRanks.fraction o.x (o.out i)
def Observation.bound (o : Observation μ) (sq : Bool) := Saturate.rate o.a o.k sq
theorem moments (o : Observation μ) :
    μ.ev o.g ≤ o.bound false ∧ μ.ev (fun i => (o.g i)^2) ≤ o.bound true := by
  have h := Saturate.pair o.a (Fin o.k)
  rw [Fintype.card_fin] at h
  have t := physicalPacked o.x o.w _ _ o.b
  have f := (t.1.trans h.1)
  rw [← suffixMoment o.b] at f
  simp only [pow_one] at f
  unfold Observation.g
  rw [o.marginal (PhysicalRanks.fraction o.x),o.marginal (fun s => (PhysicalRanks.fraction o.x s)^2)]
  exact ⟨f,t.2.trans h.2⟩
def data (t : Tapes J) (o : Word44 → Observation μ) : GuardData μ t where
  g r := (o r).g
  m r := (o r).bound false
  second r := (o r).bound true
  obs r i := fractionPos _ _
  firstBound r := (moments _).1
  secondBound r := (moments _).2
#print axioms data
end
end Short2755.Primary.RootGame.Alias29.Paths
