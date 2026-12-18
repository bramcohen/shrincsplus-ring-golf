import RootGainFinish
namespace Short2755.Primary.RootGame.Assemble
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open Grid.Join.CoverageSplit.RootInactive (both)
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 12000

variable {I S J K : Type} [Fintype I] [Fintype S] [Fintype J] [Fintype K] [DecidableEq J]

-- Extra randomness can depend on the entire history.
def extend (μ : Law S) (κ : S → Law I) : Law (S × I) where
  wt si := μ.wt si.1 * (κ si.1).wt si.2
  pos si := mul_nonneg (μ.pos _) ((κ _).pos _)
  unit := by
    rw [Fintype.sum_prod_type]
    simp only [←mul_sum,Law.unit,mul_one]

def projects (α : Law I) (μ : Law S) (π : I → S) :=
  ∀ f : S → ℚ, α.ev (fun i => f (π i)) = μ.ev f

theorem fst (μ : Law S) (κ : S → Law I) : projects (extend μ κ) μ Prod.fst := by
  intro f
  rw [Law.ev,Fintype.sum_prod_type]
  simp only [extend,←sum_mul,←mul_sum,Law.unit,mul_one,Law.ev]

def pull (x : J → S → ℚ) (π : I → S) (j : J) (i : I) := x j (π i)
variable {α : Law I} {μ : Law S} {π : I → S} {L : Distinct.Layout J K} {w : Row}
theorem passFits (h : projects α μ π) {v : J → S → ℚ} (fit : Distinct.Fits L μ w v) :
    Distinct.Fits L α w (pull v π) := by
  obtain ⟨f,g,m,b⟩ := fit
  exact ⟨f,g,fun j => (h (v j)).trans (m j),fun j l e =>
    (h (fun i => v j i*v l i)).trans_le (b j l e)⟩

omit [DecidableEq J] in
theorem passCounts (h : projects α μ π) {v : J → S → ℚ} (cnt : Counts μ w v) :
    Counts α w (pull v π) := by
  intro g hg hn
  exact (h (fun i => ∑ j, g (v j i))).trans_le (cnt g hg hn)
structure Remaining
    {q : ℕ} (a : Trial I q) (p : ℚ) (w : Row) (z : ℚ)
    (x : J → I → ℚ) (other b : I → ℚ) : Prop where
  light : a.light = sumAt (litAt x)
  extra : a.extra = paidAt x z other
  cover : ∀ i, a.tape.mx i ≤ max Alt131.c (a.light i) + a.extra i
  high : a.tape.ev other ≤ acc*Cap.U w + Cap.F w
  reduction : ∃ (y : ℕ) (f : ℕ → Fin 5 → ℚ) (out residual : I → ℚ),
    (∀ u j, 0 ≤ f u j) ∧ p ≤ uniform y f ∧
    Alt131.Bucket.rectangle f ≤ a.tape.ev out ∧
    (∀ i, out i ≤ upper a w residual i) ∧ a.tape.ev residual ≤ leftOver q

  comparison : ∀ i, (a.earlyScore i)^2 * scale^2 ≤ (sumAt x i)^2 + b i
  remainder : both w spill + 251/1000 + a.tape.ev b ≤ 694/1000*(w.second*scale^2)

theorem supply {q : ℕ} {a : Trial I q} {p z : ℚ} {other b : I → ℚ}
    {v : J → S → ℚ} (h : projects a.tape.toLaw μ π)
    (nn : ∀ j s, 0 ≤ v j s) (cnt : Counts μ w v)
    (cl : Distinct.Fits L μ w (litAt v)) (raw : Distinct.Fits L μ w v)
    (r : Remaining a p w z (pull v π) other b) :
    Inputs L a p w z (pull v π) other b :=
  ⟨r.light,r.extra,fun j i => nn j (π i),passCounts h cnt,r.cover,r.high,r.reduction,
    passFits h cl,passFits h raw,r.comparison,r.remainder⟩
#print axioms fst
#print axioms supply
end
end Short2755.Primary.RootGame.Assemble
