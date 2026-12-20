import Uniform2754ChainWarmProofTraceShadowMatrix
import Uniform2754ChainWarmProofTraceShadowRound

namespace WarmCore.Intake.Shadow
open Finset

variable {σ : Type} [DecidableEq σ] {size : σ → ℕ} {N q : ℕ} {p : ℚ}
  {I : Finset (σ × ℕ)} {K : σ → ℕ → ℚ}

/-- The linear output weight attached to a fine state, counting all
occurrences in the row. -/
def outputWeight (out : LinearRow σ) (z : σ) : ℚ :=
  ∑ i ∈ range out.count, if z = out.src i then out.coeff i else 0

theorem Supports.evaluate (h : Supports size N K I) (hq : q ≤ N) (p : ℚ) (z : σ) :
    evalK N p q (size z) (K z) =
      ∑ x ∈ I, atDegree size K x * evalK N p q (size z) (basisMass size x z) := by
  unfold evalK
  simp only [Finset.mul_sum]
  rw [sum_comm (s := I)]
  apply sum_congr rfl
  intro d _
  by_cases hd : size z+d ≤ N
  · rw [← h.recover z d hd, sum_mul, Finset.mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : q < size z+d)]
    simp

theorem eval_basisMass (N q : ℕ) (p : ℚ) (size : σ → ℕ) (z : σ) (x : σ × ℕ)
    (hlo : size x.1 ≤ x.2) (hhi : x.2 ≤ N) :
    evalK N p q (size z) (basisMass size x z) =
      if x.1 = z then p^q * (q.descFactorial x.2 : ℚ) else 0 := by
  rcases x with ⟨y,t⟩
  simp only at hlo hhi ⊢
  by_cases he : y = z
  · subst z
    rw [if_pos rfl, evalK, sum_eq_single_of_mem (t-size y) (mem_range.mpr (by omega))]
    · simp [basisMass, Nat.add_sub_of_le hlo]
    · intro d _ hd
      simp [basisMass, show t ≠ size y+d by omega]
  · simp [evalK, basisMass, he]

theorem Supports.output (h : Supports size N K I) (hq : q ≤ N)
    (cap : ∀ x ∈ I, x.2 ≤ N) (p : ℚ) (out : LinearRow σ) :
    out.eval (fun z => evalK N p q (size z) (K z)) =
      ∑ x ∈ I, atDegree size K x *
        (p^q * (q.descFactorial x.2 : ℚ) * outputWeight out x.1) := by
  unfold LinearRow.eval
  simp only [h.evaluate hq p, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  by_cases hlo : size x.1 ≤ x.2
  · simp only [eval_basisMass N q p size _ x hlo (cap x hx), outputWeight, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    split <;> simp [mul_assoc]
  · simp [atDegree, hlo]

#print axioms Supports.output

/-- A class that keeps the absolute degree and an upper readout weight
gives an upper price for the entire formal run. The weight may overcount
ineligible states, for example by using only a live-count indicator. -/
theorem class_output {κ : Type} [DecidableEq κ]
    {C : Finset κ} {cls : σ × ℕ → κ} {A : κ → ℚ}
    (supp : Supports size N K I) (hq : q ≤ N) (hp : 0 ≤ p)
    (cap : ∀ x ∈ I, x.2 ≤ N) (cover : ∀ x ∈ I, cls x ∈ C)
    (nonneg : ∀ z d, 0 ≤ K z d) (bound : ∀ c ∈ C, classSum I cls (atDegree size K) c ≤ A c)
    (out : LinearRow σ) (degree : κ → ℕ) (weight : κ → ℚ)
    (hdeg : ∀ x ∈ I, degree (cls x) = x.2)
    (hwt : ∀ x ∈ I, outputWeight out x.1 ≤ weight (cls x))
    (hw : ∀ c ∈ C, 0 ≤ weight c) :
    out.eval (fun z => evalK N p q (size z) (K z)) ≤
      ∑ c ∈ C, A c * (p^q * (q.descFactorial (degree c) : ℚ) * weight c) := by
  rw [supp.output hq cap]
  apply class_price_le cover _ _ bound
  · intro c hc
    exact mul_nonneg (mul_nonneg (pow_nonneg hp _) (Nat.cast_nonneg _)) (hw c hc)
  · intro x _
    unfold atDegree
    split
    · exact nonneg _ _
    · exact le_rfl
  · intro x hx
    rw [hdeg x hx]
    exact mul_le_mul_of_nonneg_left (hwt x hx) (mul_nonneg (pow_nonneg hp _) (Nat.cast_nonneg _))

#print axioms class_output
end WarmCore.Intake.Shadow
