import RootEarlyProject
namespace Short2755.Primary.RootGame
open Windows Coverage Credit RateAudit Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {I : Type} [Fintype I] (μ : Law I)
    {J : I → Type} [∀ i, Fintype (J i)] (ν : ∀ i, Law (J i))

def jointLaw : Law (Σ i, J i) where
  wt j := μ.wt j.1 * (ν j.1).wt j.2
  pos j := mul_nonneg (μ.pos _) ((ν j.1).pos _)
  unit := by
    rw [Fintype.sum_sigma,← μ.unit]
    apply sum_congr rfl
    intro i _
    change (∑ j, μ.wt i * (ν i).wt j) = _
    rw [← mul_sum,(ν i).unit,mul_one]

theorem jointLaw.ev (f : (Σ i, J i) → ℚ) :
    (jointLaw μ ν).ev f = μ.ev (fun i => (ν i).ev fun j => f ⟨i,j⟩) := by
  unfold Law.ev
  rw [Fintype.sum_sigma]
  simp only [jointLaw,mul_sum,mul_assoc]

theorem jointLaw.projects (f : I → ℚ) :
    (jointLaw μ ν).ev (fun z => f z.1) = μ.ev f := by
  rw [jointLaw.ev]
  simp only [const]

theorem jointLaw.conditional {q : ℕ} (a : ∀ i, FactorialCount (ν i) q)
    (f : I → ℚ) (hf : ∀ i, 0 ≤ f i) (j : ℕ) :
    (jointLaw μ ν).ev (fun z => f z.1 * (((a z.1).n z.2).choose j : ℚ)) ≤
      μ.ev f * ((q.choose j : ℚ)*s^j) := by
  rw [jointLaw.ev]
  apply le_trans (b:=μ.ev (fun i => f i * ((q.choose j : ℚ)*s^j)))
  · apply mono
    intro i
    change (ν i).ev (fun k => f i * (((a i).n k).choose j : ℚ)) ≤ _
    rw [mul]
    exact mul_le_mul_of_nonneg_left ((a i).moments j) (hf i)
  unfold Law.ev
  simp only [sum_mul,mul_assoc,le_refl]

def jointLaw.count {q : ℕ} (a : ∀ i, FactorialCount (ν i) q) :
    FactorialCount (jointLaw μ ν) q where
  n z := (a z.1).n z.2
  bounded z := (a z.1).bounded z.2
  moments j := by
    simpa only [one_mul,const] using jointLaw.conditional μ ν a (fun _ => 1) (fun _ => zero_le_one) j

#print axioms jointLaw.count
end
end Short2755.Primary.RootGame
