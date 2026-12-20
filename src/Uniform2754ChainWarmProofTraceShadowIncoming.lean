import Uniform2754ChainWarmProofTraceShadowCollect
import Uniform2754ChainWarmProofTraceShadowPad

namespace WarmCore.Intake.Shadow
open Finset

variable {σ : Type} {size : σ → ℕ} {x : σ}
  (base m : ℕ) (dest : size x = base + m)
  (src : ℕ → ℕ → σ) (hs : ∀ c C, size (src c C) = base + c)
  {ρ w : ℚ} (hρ : 1 ≤ ρ) (hw : 0 ≤ w)

include dest hs hρ hw
/-- Emit a single incoming edge when the degrees total m. The weight w
includes the feed multiplicity and the decoded cube slot. -/
def incoming (c C h t j : ℕ) : Row σ size x :=
  if hv : h+t+j = m ∧ h+t ≤ c then
    Row.single (src c C)
      { s := base + c
        j := j
        drop := c-(h+t)
        balance := by omega
        scale := ((C.choose h * 4^h * ((c-C).choose t * 2^t) : ℕ) : ℚ) * ρ^j * w / j.factorial
        nonneg := div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (zero_le_one.trans hρ) _)) hw) (Nat.cast_nonneg _) }
      (hs c C).symm
  else Row.empty size x

theorem apply_incoming (q c C h t j : ℕ) (ht : h+t ≤ c) (W : σ → ℚ) :
    (incoming base m dest src hs hρ hw c C h t j).applyQ q W =
      W (src c C) * ageFactor q base c C h t j m ρ * w := by
  unfold incoming ageFactor
  by_cases hm : h+t+j = m
  · rw [dif_pos ⟨hm, ht⟩, Row.apply_single, if_pos hm]
    simp only [Nat.cast_mul]
    have hf : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
  · rw [dif_neg (fun h => hm h.1), Row.apply_empty, if_neg hm, mul_zero, zero_mul]

def incomingAge (N : ℕ) : Row σ size x :=
  Row.collect (fun c => Row.collect (fun C => Row.collect (fun h =>
    Row.collect (fun t => Row.collect (fun j => incoming base m dest src hs hρ hw c C h t j)
      (N+1)) (c-C+1)) (C+1)) (min c 1+1)) (N-base+1)

theorem apply_incomingAge (N q : ℕ) (W : σ → ℚ) :
    (incomingAge base m dest src hs hρ hw N).applyQ q W =
      (paddedAge N q base m hρ src).eval W * w := by
  simp only [incomingAge, Row.apply_collect, paddedAge, LinearRow.eval_batch,
    LinearRow.eval_atom, sum_mul]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro C hC
  apply sum_congr rfl
  intro h hh
  apply sum_congr rfl
  intro t ht
  apply sum_congr rfl
  intro j _
  simp only [mem_range] at hC hh ht
  exact apply_incoming base m dest src hs hρ hw q c C h t j (by omega) W

#print axioms apply_incomingAge
end WarmCore.Intake.Shadow
