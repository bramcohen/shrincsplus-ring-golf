import HeavyFinalRound2752

/-! FinalDate2752, loss before discard and before the next reset.
Index by source, even when two resets have the same new state. -/
namespace Uniform2752.Heavy.Final
open Finset
noncomputable section
set_option autoImplicit false
variable {I : Type} [Fintype I]

def deficit (w : I → ℚ) (v u : I → ℕ) :=
  ∑ i, w i * ((v i : ℚ) - u i)

theorem discard (w : I → ℚ) (v u k : I → ℕ) :
    deficit w v k = deficit w v u + deficit w u k := by
  unfold deficit
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

def rounded (edges : I → List Edge) (v k : I → ℕ) :=
  ∑ i, ((edges i).map (fun e => e.cost (v i) - e.cost (k i))).sum

theorem layer (w : I → ℚ) (pos : ∀ i, 0 < w i)
    (v k : I → ℕ) (le : ∀ i, k i ≤ v i) (edges : I → List Edge)
    (g C z : ℚ) (hg : 0 ≤ g)
    (rate : ∀ i, ((edges i).map Edge.rate).sum ≤ g * w i)
    (size : (∑ i, 5 * ((edges i).length : ℚ)) ≤ C)
    (loss : deficit w v k ≤ z) :
    rounded edges v k ≤ if z = 0 then 0 else g*z+C := by
  unfold rounded
  split
  · next hz =>
    have same : v = k := by
      funext i
      have nn (j : I) : 0 ≤ w j * ((v j : ℚ) - k j) :=
        mul_nonneg (pos j).le (sub_nonneg.mpr (by exact_mod_cast le j))
      have hi := (single_le_sum (f := fun j => w j * ((v j : ℚ) - k j))
        (fun j _ => nn j) (mem_univ i)).trans loss
      rw [hz] at hi
      by_contra h
      have lt : (k i : ℚ) < v i := by exact_mod_cast lt_of_le_of_ne (le i) (Ne.symm h)
      exact (not_lt_of_ge hi) (mul_pos (pos i) (sub_pos.mpr lt))
    subst k
    simp
  · calc
      _ ≤ ∑ i, (g * w i * ((v i : ℚ) - k i) + 5 * (edges i).length) :=
        sum_le_sum fun i _ => source_diff _ _ _ (le i) _ (rate i)
      _ = g * deficit w v k + ∑ i, 5 * ((edges i).length : ℚ) := by
        simp only [deficit, sum_add_distrib, mul_sum, mul_assoc]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left loss hg) size

theorem propagate (w : I → ℚ) (pos : ∀ i, 0 < w i)
    (full small kept : ℕ → I → ℕ) (edges : ℕ → I → List Edge)
    (g C Z : ℕ → ℚ) (T : ℕ)
    (init : full 0 = small 0) (start : 0 ≤ Z 0)
    (le : ∀ t < T, ∀ i, kept t i ≤ full t i)
    (ng : ∀ t < T, 0 ≤ g t)
    (rate : ∀ t < T, ∀ i, ((edges t i).map Edge.rate).sum ≤ g t * w i)
    (size : ∀ t < T, (∑ i, 5 * ((edges t i).length : ℚ)) ≤ C t)
    (step : ∀ t < T, deficit w (full (t+1)) (small (t+1)) =
      rounded (edges t) (full t) (kept t))
    (check : ∀ t < T, let z := Z t + deficit w (small t) (kept t);
                       (if z = 0 then 0 else g t*z+C t) ≤ Z (t+1)) :
    deficit w (full T) (small T) ≤ Z T := by
  suffices h : ∀ t ≤ T, deficit w (full t) (small t) ≤ Z t from h T le_rfl
  intro t
  induction t with
  | zero => intro _; simpa [deficit,init] using start
  | succ t ih =>
    intro ht
    have lt : t < T := ht
    rw [step t lt]
    exact (layer w pos _ _ (le t lt) _ _ _ _ (ng t lt) (rate t lt) (size t lt)
      ((discard w (full t) (small t) (kept t)).le.trans
        (add_le_add_left (ih lt.le) _))).trans (check t lt)

#print axioms discard
#print axioms layer
#print axioms propagate
end
end Uniform2752.Heavy.Final
