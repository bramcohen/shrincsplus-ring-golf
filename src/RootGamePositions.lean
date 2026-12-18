import RootGameMean
namespace Short2755.Primary.RootGame
open Windows Coverage Credit RateAudit Finset
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
variable (μ : Law I) (f : J → I → ℚ)

def sumAt (i : I) := ∑ j, f j i
def diagonal := ∑ j, μ.ev (fun i => (f j i)^2)
def pairs := ∑ j, ∑ k, if j = k then 0 else μ.ev (fun i => f j i * f k i)

omit [DecidableEq J] in
theorem interchange (v : J → I → ℚ) :
    μ.ev (fun i => ∑ j, v j i) = ∑ j, μ.ev (v j) := by
  simp only [Law.ev,mul_sum]
  exact sum_comm

theorem square :
    μ.ev (fun i => (sumAt f i)^2) = diagonal μ f + pairs μ f := by
  unfold sumAt diagonal pairs
  simp only [pow_two,sum_mul,mul_sum,interchange]
  rw [sum_comm,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have e (k : J) :
      μ.ev (fun i => f j i * f k i) =
      (if j = k then μ.ev (fun i => f j i * f j i) else 0) +
      (if j = k then 0 else μ.ev (fun i => f j i * f k i)) := by
    by_cases h : j = k <;> simp [h]
  rw [sum_congr (s₁:=univ) rfl (fun k _ => e k)]
  simp [sum_add_distrib]

theorem varianceEq :
    variance μ (sumAt f) = diagonal μ f + pairs μ f - (μ.ev (sumAt f))^2 := by
  have h := centered μ (sumAt f) (μ.ev (sumAt f))
  simp only [sub_add_cancel,square] at h
  linarith only [h]

-- A one-sided, aggregate comparison suffices. No pairwise independence is used.
theorem varianceBound (m v : ℚ) (nn : 0 ≤ μ.ev (sumAt f))
    (mean : μ.ev (sumAt f) ≤ m)
    (diag : diagonal μ f ≤ v)
    (joint : pairs μ f ≤ (1+1/10^6)*(μ.ev (sumAt f))^2) :
    variance μ (sumAt f) ≤ v + m^2/10^6 := by
  rw [varianceEq]
  linarith only [diag,joint,pow_le_pow_left₀ nn mean 2]

theorem moments (t : Tape I) (r : Raw) (y : I → ℚ)
    (positive : 0 ≤ r.muLo) (heavy : 0 ≤ r.heavyM)
    (cover : ∀ i, t.mx i ≤ max Alt131.c (sumAt f i) + y i)
    (nn : 0 ≤ t.ev (sumAt f))
    (mean : t.ev (sumAt f) ≤ acc*(r.muLo-r.heavyM))
    (diag : diagonal t.toLaw f ≤ acc^2*r.off)
    (joint : pairs t.toLaw f ≤ (1+1/10^6)*(t.ev (sumAt f))^2)
    (other : t.ev y ≤ extras r) :
    Moments t r (sumAt f) y := by
  have ha : 0 ≤ acc := by decide +kernel
  have hd : 0 < D .equal := div_pos (repricing .equal).1 (by norm_num)
  have hv := varianceBound t.toLaw f _ _ nn
    (mean.trans (mul_le_mul_of_nonneg_left (sub_le_self _ heavy) ha)) diag joint
  refine ⟨positive,cover,mean,add_le_add ?_ (mul_le_mul_of_nonneg_left other (by positivity))⟩
  exact hv.trans_eq (by unfold scatter; ring)
#print axioms moments
end
end Short2755.Primary.RootGame
