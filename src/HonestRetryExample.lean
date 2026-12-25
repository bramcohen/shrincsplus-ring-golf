import HonestRetryBound

/-! Why the two local hypotheses are distinct (CHECKLIST 3.2).
At the two absolute upper bounds the issue probability can be
1/120000 − 1/10^10, strictly below the original issue floor.
Use a uniform finite draw, counting intervals without enumerating them. -/

namespace Alias29.SignRetry
open Finset
open scoped BigOperators

private theorem below {n : ℕ} (m : Fin n) :
    (𝔼 i : Fin n, if i < m then (1 : ℚ) else 0) = (m.val : ℚ) / n := by
  have h : univ.filter (fun i => i < m) = Iio m := by ext; simp
  rw [Fintype.expect_eq_sum_div_card, sum_boole, h, Fin.card_Iio, Fintype.card_fin]

/-- Realize exact issue and charge counts on a finite uniform draw.
Only the two interval endpoints matter, even on a very large alphabet. -/
theorem interval_visit {A : Type} [Fintype A] {N : ℕ} (e : A ≃ Fin N)
    (i j : Fin N) (hij : i ≤ j) :
    ∃ visit : Visit Unit A, ∀ n k s,
      (𝔼 x, issued (visit n k s x)) = (i.val : ℚ) / N ∧
      (𝔼 x, charged (visit n k s x)) = (j.val : ℚ) / N := by
  refine ⟨fun _ _ _ x => if e x < i then .issue else if e x < j then .retry () else .skip (),
    fun n k s => ⟨?_, ?_⟩⟩
  · refine (Fintype.expect_equiv e _ _ ?_).trans (below i)
    intro x
    dsimp only
    split_ifs <;> rfl
  · refine (Fintype.expect_equiv e _ _ ?_).trans (below j)
    intro x
    dsimp only
    split_ifs <;> first | rfl | omega

/-- Among 30 billion equally likely outcomes there are 249,997 issues,
three retries, and the rest skip. Even with a single safe state, the
absolute bounds do not imply the default `Valid` hypothesis. -/
theorem absolute_not_envelope {fuel slots : ℕ} (hn : 0 < fuel) (hk : 0 < slots) :
    ∃ visit : Visit Unit (Fin 30000000000),
      Valid visit (fun _ => True) fuel slots .absolute ∧
      ¬ Valid visit (fun _ => True) fuel slots := by
  let i : Fin 30000000000 := ⟨249997, by decide⟩
  let j : Fin 30000000000 := ⟨250000, by decide⟩
  obtain ⟨visit, counts⟩ := interval_visit (Equiv.refl _) i j (by decide +kernel)
  refine ⟨visit, ⟨?_, ?_⟩, ?_⟩
  · intro n _ k _ s _
    rw [Rates, (counts n k s).1, (counts n k s).2, RateForm.holds]
    decide +kernel
  · intro n _ k _ s _ x
    cases visit n k s x <;> trivial
  · intro v
    have h := v.rates 0 hn 0 hk () trivial
    rw [Rates, (counts 0 0 ()).1, (counts 0 0 ()).2, RateForm.holds] at h
    exact (by decide +kernel : ¬ 1/120000 ≤ (249997 : ℚ) / 30000000000) h.1

#print axioms interval_visit
#print axioms absolute_not_envelope
end Alias29.SignRetry
