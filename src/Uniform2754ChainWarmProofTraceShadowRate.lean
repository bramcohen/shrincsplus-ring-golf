import Uniform2754ChainWarmProofTraceShadowInflation
import Uniform2754ChainWarmProofTraceShadowTransition

namespace WarmCore.Intake.Shadow
open Proposal

variable {σ : Type} {size : σ → ℕ} {x : σ}

namespace Row.CubeBound

theorem empty : CubeBound (Row.empty size x) (Row.empty size x) := by
  constructor
  · rfl
  · intro i _; rfl
  · intro i _; rfl
  · intro i h; exact (Nat.not_lt_zero i h).elim

theorem append {A B C D : Row σ size x} (h : A.CubeBound B) (k : C.CubeBound D) :
    (A.append C).CubeBound (B.append D) := by
  constructor
  · simp only [Row.append, h.count, k.count]
  · intro i hi
    simp only [Row.append, ← h.count] at hi ⊢
    split
    next hu => exact h.source i hu
    next hu => exact k.source _ (by omega)
  · intro i hi
    simp only [Row.append, ← h.count] at hi ⊢
    split
    next hu => exact h.arrivals i hu
    next hu => exact k.arrivals _ (by omega)
  · intro i hi
    simp only [Row.append, ← h.count] at hi ⊢
    split
    next hu => exact h.scale i hu
    next hu => exact k.scale _ (by omega)

theorem collect {A B : ℕ → Row σ size x} {n : ℕ} (h : ∀ i < n, (A i).CubeBound (B i)) :
    (Row.collect A n).CubeBound (Row.collect B n) := by
  induction n with
  | zero => exact empty
  | succ n ih => exact (ih fun i hi => h i (by omega)).append (h n (by omega))

end Row.CubeBound

theorem incomingAge_bound (base m : ℕ) (dest : size x = base + m)
    (src : ℕ → ℕ → σ) (hs : ∀ c C, size (src c C) = base+c)
    {ρ a b : ℚ} (hρ : 1 ≤ ρ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ cubeFactor*b)
    (N : ℕ) :
    (incomingAge base m dest src hs hρ ha N).CubeBound
      (incomingAge base m dest src hs hρ hb N) := by
  unfold incomingAge
  apply Row.CubeBound.collect
  intro c _
  apply Row.CubeBound.collect
  intro C _
  apply Row.CubeBound.collect
  intro u _
  apply Row.CubeBound.collect
  intro t _
  apply Row.CubeBound.collect
  intro j _
  unfold incoming
  split
  · refine ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    intro i _
    simp only [Row.single]
    rw [← mul_div_assoc, mul_left_comm cubeFactor]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hρ) _))) (Nat.cast_nonneg _)
  · exact Row.CubeBound.empty

theorem transition_bound (cell : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ)
    (hc : ∀ k i g c F G C, size (cell k i g c F G C) = k+i+g+c)
    (N l i g F G : ℕ) (hx : size x = l+i+g) {ρ : ℚ} (hρ : 1 ≤ ρ)
    {A B : ℕ → ℕ → ℚ} (ha : ∀ n t, 0 ≤ A n t) (hb : ∀ n t, 0 ≤ B n t)
    (h : ∀ n ≤ l, ∀ t ≤ n, A n t ≤ cubeFactor * B n t) :
    (transition cell hc N l i g F G hx hρ A ha).CubeBound
      (transition cell hc N l i g F G hx hρ B hb) := by
  unfold transition
  apply Row.CubeBound.collect
  intro n hn
  apply Row.CubeBound.collect
  intro t ht
  apply Row.CubeBound.collect
  intro u _
  split
  · apply incomingAge_bound
    rw [mul_left_comm cubeFactor]
    exact mul_le_mul_of_nonneg_left (h n (by omega) t (by omega)) (Nat.cast_nonneg _)
  · exact Row.CubeBound.empty

#print axioms transition_bound
end WarmCore.Intake.Shadow
