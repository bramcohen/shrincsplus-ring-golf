import Uniform2754ChainLateProofDpPaths
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
open scoped Classical
noncomputable section
variable {D K : Type}

theorem carry_cover (stop : ℕ) (fee : ℕ → D → ℚ) (mass : D → ℚ)
    (nodes : ℕ → K → Finset D) (cap : ℕ → K → ℚ) (carry : ℕ → K → D → ℚ)
    (positive : ∀ d, 0 ≤ mass d) (nonneg : ∀ t < stop, ∀ d, 0 ≤ fee t d)
    (one : ∀ t b d, 1 ≤ carry t b d) (endAt : ∀ b d, carry stop b d = 1)
    (leaf : ∀ b, (∑ d ∈ nodes stop b, mass d) ≤ cap stop b)
    (step : ∀ t < stop, ∀ b, ∃ B : Finset (K × ℚ),
      (∀ c ∈ B, 0 ≤ c.2) ∧
      (∀ d ∈ nodes t b, ∃ c ∈ B, d ∈ nodes (t+1) c.1 ∧
        fee t d * carry t b d ≤ c.2 * carry (t+1) c.1 d) ∧
      (∑ c ∈ B, c.2 * cap (t+1) c.1) ≤ cap t b)
    (t : ℕ) (ht : t ≤ stop) (b : K) :
    (∑ d ∈ nodes t b, suffix stop fee mass t d) ≤ cap t b := by
  let pay := fun u k d => carry u k d * suffix stop fee mass u d
  have pos (u : ℕ) (d : D) : 0 ≤ suffix stop fee mass u d :=
    mul_nonneg (prod_nonneg fun _ hu => nonneg _ (mem_Ico.mp hu).2 d) (positive d)
  refine le_trans (b := ∑ d ∈ nodes t b, pay t b d)
    (sum_le_sum fun d _ => le_mul_of_one_le_left (pos _ _) (one _ _ _)) ?_
  induction ht using Nat.decreasingInduction generalizing b with
  | self => simpa [pay,suffix,endAt] using leaf b
  | of_succ u lt ih =>
    obtain ⟨B,nn,hit,bound⟩ := step u lt b
    refine (sum_cover _ B (fun c => nodes (u+1) c.1) (pay u b)
      (fun c d => c.2 * pay (u+1) c.1 d) (fun c hc d _ => mul_nonneg (nn _ hc)
        (mul_nonneg (zero_le_one.trans (one _ _ _)) (pos _ _))) ?_).trans ?_
    · intro d hd
      obtain ⟨c,hc,m,h⟩ := hit d hd
      refine ⟨c,hc,m,?_⟩
      have eq : Ico u stop = insert u (Ico (u+1) stop) := by
        ext i
        simp only [mem_insert,mem_Ico]
        omega
      have first : suffix stop fee mass u d = fee u d * suffix stop fee mass (u+1) d := by
        unfold suffix
        rw [eq,prod_insert (by simp),mul_assoc]
      unfold pay
      rw [first,←mul_assoc,mul_comm (carry u b d),←mul_assoc]
      exact mul_le_mul_of_nonneg_right h (pos _ _)
    · refine le_trans ?_ bound
      apply sum_le_sum
      intro c hc
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (ih c.1) (nn c hc)

#print axioms carry_cover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
