import CompletenessUnion

/-! Two layout-free tail lemmas for the completeness field (CHECKLIST section 3).

* `cap_tail`: the Markov step for the cycle cap.  If the probability `P` of exceeding the cap
  satisfies `P * ρ^N ≤ M` (a moment bound: the expected value of `ρ ^ cost` is at most `M`
  already gives it on the event) and the room `M * 2^a ≤ ρ^N` holds, then `P ≤ 1/2^a`.
  The numbers `ρ`, `M`, `N`, `a` are parameters; nothing about a candidate is used.
* `tail_compose`: an event contained in the union of two events has probability at most the
  sum; used to compose the retry tail and the cycle-cap tail into the per-message tail `eT`.
* `budget_numbers`: with `eT = 1/2^389 + 1/2^388`, any key bound `eK ≤ 28/2^133` satisfies the
  budget `eK + 2^256 * eT ≤ FAILURE` of `completeness_of_lost_key`. -/
namespace ShrincsGolf.Submission
open Alias29.Contest OracleComp OracleComp.EvalDist
set_option autoImplicit false

theorem cap_tail (P : ENNReal) (ρ M : ℝ) (N a : ℕ) (hρ : 0 < ρ)
    (h : P * ENNReal.ofReal (ρ ^ N) ≤ ENNReal.ofReal M) (room : M * 2 ^ a ≤ ρ ^ N) :
    P ≤ 1 / (2 : ENNReal) ^ a := by
  have hx : ENNReal.ofReal (ρ ^ N) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hρ N)).ne'
  calc P ≤ ENNReal.ofReal M / ENNReal.ofReal (ρ ^ N) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hx) (Or.inl ENNReal.ofReal_ne_top)).mpr h
    _ ≤ 1 / (2 : ENNReal) ^ a := by
        rw [ENNReal.div_le_iff hx ENNReal.ofReal_ne_top]
        have e : (1 : ENNReal) / 2 ^ a = ENNReal.ofReal (1 / 2 ^ a) := by
          rw [ENNReal.ofReal_div_of_pos (by positivity)]
          simp [ENNReal.ofReal_pow]
        rw [e, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have : M ≤ ρ ^ N / 2 ^ a := (le_div_iff₀ (by positivity)).mpr room
        calc M ≤ ρ ^ N / 2 ^ a := this
          _ = 1 / 2 ^ a * ρ ^ N := by ring

theorem tail_compose {α : Type} (mx : ProbComp α) (e e1 e2 : α → Prop)
    (h : ∀ a, e a → e1 a ∨ e2 a) :
    Pr[e | mx] ≤ Pr[e1 | mx] + Pr[e2 | mx] := by
  classical
  have u := probEvent_exists_finset_le_sum (Finset.univ : Finset Bool) mx
    (fun (b : Bool) (a : α) => if b = true then e1 a else e2 a)
  simp only [Finset.mem_univ, true_and] at u
  refine (probEvent_mono (fun a _ ha => ?_)).trans (u.trans ?_)
  · rcases h a ha with h1 | h2
    · exact ⟨true, by simpa using h1⟩
    · exact ⟨false, by simpa using h2⟩
  · rw [Fintype.sum_bool]
    simp [add_comm]

theorem budget_numbers {eK : ENNReal} (hK : eK ≤ 28 / 2 ^ 133) :
    eK + (2 : ENNReal) ^ 256 * (1 / 2 ^ 389 + 1 / 2 ^ 388) ≤ FAILURE := by
  refine (add_le_add hK le_rfl).trans ?_
  have h1 : (28 : ENNReal) / 2 ^ 133 = ENNReal.ofReal (28 / 2 ^ 133) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity)]
    simp [ENNReal.ofReal_pow]
  have h2 : (2 : ENNReal) ^ 256 * (1 / 2 ^ 389 + 1 / 2 ^ 388) =
      ENNReal.ofReal (2 ^ 256 * (1 / 2 ^ 389 + 1 / 2 ^ 388)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by positivity)]
    simp [ENNReal.ofReal_pow]
  have h3 : (1 : ENNReal) / 2 ^ 128 = ENNReal.ofReal (1 / 2 ^ 128) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity)]
    simp [ENNReal.ofReal_pow]
  have real : ENNReal.ofReal (28 / 2 ^ 133) + ENNReal.ofReal (2 ^ 256 * (1 / 2 ^ 389 + 1 / 2 ^ 388))
      ≤ ENNReal.ofReal (1 / 2 ^ 128) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hF : FAILURE = ENNReal.ofReal (1 / 2 ^ 128) := by unfold FAILURE; exact h3
  rw [hF]
  calc (28 : ENNReal) / 2 ^ 133 + (2 : ENNReal) ^ 256 * (1 / 2 ^ 389 + 1 / 2 ^ 388)
      = ENNReal.ofReal (28 / 2 ^ 133) +
        ENNReal.ofReal (2 ^ 256 * (1 / 2 ^ 389 + 1 / 2 ^ 388)) := by rw [← h1, ← h2]
    _ ≤ ENNReal.ofReal (1 / 2 ^ 128) := real

end ShrincsGolf.Submission
