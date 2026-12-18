import Uniform2754HighSourceOrderedLayer
/-!
The sequential (Markov) coupling lemma, generic (amine-s1), step C2-generic.  DRAFT, UNTESTED (not built).  No `sorry`.

Two finite chains over `n` steps.  The MODEL lives on a finite preordered type `Sg` with step weights `M n : Sg → Sg → ℚ` (index = steps remaining).  The TRUE
process lives on a finite type `H` of histories with step weights `T n : H → H → ℚ`; `σ : H → Sg` reads the model state off a history (for the ordered
cells `Sg` = (resolution prefix, helper status), `H` = the helper's ticket history).  Hypotheses, each a one-step statement:
  * model monotone: `s ≤ s'` gives `M n s` dominated by `M n s'`;
  * true dominated by model: the `σ`-image law of `T n h` is dominated by `M n (σ h)`, for every history `h` (the conditional rate bound).
Conclusion: for every nonnegative monotone `g`, the `n`-step expectation of `g ∘ σ` under the true process from `h` is at most the model's from `σ h`.
Taking `g` = an indicator of an up-set of resolution vectors (or any monotone function of them) gives the joint domination `C2` needs.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace OrderedChain
open Finset
noncomputable section

/-- `n`-step expectation of `g` under the model weights. -/
def EM {Sg : Type} [Fintype Sg] (M : ℕ → Sg → Sg → ℚ) (g : Sg → ℚ) : ℕ → Sg → ℚ
  | 0 => g
  | n+1 => fun s => ∑ s', M n s s' * EM M g n s'

/-- `n`-step expectation of `g` under the true weights. -/
def ET {H : Type} [Fintype H] (T : ℕ → H → H → ℚ) (g : H → ℚ) : ℕ → H → ℚ
  | 0 => g
  | n+1 => fun h => ∑ h', T n h h' * ET T g n h'

theorem EM_mono {Sg : Type} [Fintype Sg] [Preorder Sg] (M : ℕ → Sg → Sg → ℚ)
    (hM0 : ∀ n s s', 0 ≤ M n s s') (hMono : ∀ n s s', s ≤ s' → Dominates (M n s) (M n s'))
    (g : Sg → ℚ) (g0 : ∀ s, 0 ≤ g s) (gm : ∀ s s', s ≤ s' → g s ≤ g s') :
    ∀ n, (∀ s, 0 ≤ EM M g n s) ∧ (∀ s s', s ≤ s' → EM M g n s ≤ EM M g n s') := by
  intro n
  induction n with
  | zero => exact ⟨g0, gm⟩
  | succ n ih =>
    refine ⟨fun s => ?_, fun s s' hss => ?_⟩
    · simp only [EM]
      exact sum_nonneg fun s'' _ => mul_nonneg (hM0 n s s'') (ih.1 s'')
    · simp only [EM]
      exact dominates_sum_mono (hMono n s s' hss) (EM M g n) ih.1 ih.2

/-- **Sequential domination.**  The true `n`-step expectation of a nonnegative monotone function of the model state is at most the model's. -/
theorem ET_le {Sg H : Type} [Fintype Sg] [DecidableEq Sg] [Preorder Sg] [Fintype H] (M : ℕ → Sg → Sg → ℚ)
    (T : ℕ → H → H → ℚ) (σ : H → Sg)
    (hT0 : ∀ n h h', 0 ≤ T n h h') (hM0 : ∀ n s s', 0 ≤ M n s s')
    (hMono : ∀ n s s', s ≤ s' → Dominates (M n s) (M n s'))
    (hdom : ∀ n h, Dominates (fun s' => ∑ h', if σ h' = s' then T n h h' else 0) (M n (σ h)))
    (g : Sg → ℚ) (g0 : ∀ s, 0 ≤ g s) (gm : ∀ s s', s ≤ s' → g s ≤ g s') :
    ∀ n h, ET T (fun h => g (σ h)) n h ≤ EM M g n (σ h) := by
  have hem := EM_mono M hM0 hMono g g0 gm
  intro n
  induction n with
  | zero => intro h; exact le_rfl
  | succ n ih =>
    intro h
    simp only [ET, EM]
    calc ∑ h', T n h h' * ET T (fun h => g (σ h)) n h'
        ≤ ∑ h', T n h h' * EM M g n (σ h') :=
          sum_le_sum fun h' _ => mul_le_mul_of_nonneg_left (ih h') (hT0 n h h')
      _ = ∑ s', (∑ h', if σ h' = s' then T n h h' else 0) * EM M g n s' := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h' _ => ?_
          simp [ite_mul]
      _ ≤ ∑ s', M n (σ h) s' * EM M g n s' :=
          dominates_sum_mono (hdom n h) (EM M g n) (hem n).1 (hem n).2

#print axioms ET_le
end
end OrderedChain
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
