import RootEarlyExperiment
namespace Short2755.Primary.RootGame.Counter92
open Windows Coverage Credit RateAudit Finset
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist ProbComp
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

/-- The finite, rational sample of an actual probabilistic computation. Keeping
the full result permits other scores to depend on the same realization. -/
structure Sample {A : Type} (p : ProbComp A) where
  I : Type
  [finite : Fintype I]
  law : Law I
  pos : ∀ i, 0 < law.wt i
  out : I → A
  exact_ev : ∀ f : A → ℝ≥0∞,
    ∑ i, ENNReal.ofReal (law.wt i : ℝ) * f (out i) = expectedValue p f

attribute [instance] Sample.finite

variable {A : Type} {p : ProbComp A}

theorem represented (p : ProbComp A) : Nonempty (Sample p) := by
  induction p using ProbComp.inductionOn with
  | pure x =>
    exact ⟨⟨Unit,⟨fun _ => 1, by simp, by simp⟩, by simp, fun _ => x, by simp⟩⟩
  | query_bind n mx ih =>
    let r (k) := Classical.choice (ih k)
    let J := Σ k, (r k).I
    let wt (j : J) := ((n:ℚ)+1)⁻¹ * (r j.1).law.wt j.2
    have hp (j : J) : 0 < wt j :=
      mul_pos (by positivity) ((r j.1).pos j.2)
    have hu : ∑ j, wt j = 1 := by
      unfold J wt
      rw [Fintype.sum_sigma]
      trans ∑ _k : Fin (n+1), ((n:ℚ)+1)⁻¹
      · apply sum_congr rfl
        intro k _
        change (∑ i, ((n:ℚ)+1)⁻¹ * (r k).law.wt i) = _
        rw [← mul_sum,(r k).law.unit,mul_one]
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      exact mul_inv_cancel₀ (by positivity)
    refine ⟨⟨J,⟨wt,fun j => (hp j).le,hu⟩,hp,fun j => (r j.1).out j.2,?_⟩⟩
    intro f
    rw [expectedValue_bind,expectedValue_def,tsum_fintype,Fintype.sum_sigma]
    apply sum_congr rfl
    intro k _
    rw [probOutput_uniformFin,← (r k).exact_ev f,mul_sum]
    apply sum_congr rfl
    intro i _
    change ENNReal.ofReal ((((n:ℚ)+1)⁻¹ * (r k).law.wt i : ℚ) : ℝ) * _ = _
    push_cast
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_one,mul_assoc]

theorem Sample.lift (r : Sample p) (f : A → ℚ) (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (r.law.ev (fun i => f (r.out i)) : ℝ) =
      expectedValue p (fun x => ENNReal.ofReal (f x : ℝ)) := by
  rw [← r.exact_ev,Law.ev,Rat.cast_sum]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Rat.cast_nonneg.mpr
    (mul_nonneg (r.law.pos i) (hf _)))]
  apply sum_congr rfl
  intro i _
  rw [Rat.cast_mul,ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (r.law.pos _))]

#print axioms represented
#print axioms Sample.lift
end
end Short2755.Primary.RootGame.Counter92
