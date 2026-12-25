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

/-- Among 30 billion equally likely outcomes there are 249,997 issues,
three retries, and the rest skip. Even with a single safe state, the
absolute bounds do not imply the default `Valid` hypothesis. -/
theorem absolute_not_envelope {fuel slots : ℕ} (hn : 0 < fuel) (hk : 0 < slots) :
    ∃ visit : Visit Unit (Fin 30000000000),
      Valid visit (fun _ => True) fuel slots .absolute ∧
      ¬ Valid visit (fun _ => True) fuel slots := by
  let i : Fin 30000000000 := ⟨249997, by decide⟩
  let j : Fin 30000000000 := ⟨250000, by decide⟩
  let visit : Visit Unit (Fin 30000000000) := fun _ _ _ x =>
    if x < i then .issue else if x < j then .retry () else .skip ()
  have issue (n k : ℕ) (s : Unit) :
      (𝔼 x, issued (visit n k s x)) = (249997 : ℚ) / 30000000000 := by
    refine Eq.trans ?_ (below i)
    apply Finset.expect_congr rfl
    intro x _
    unfold visit
    split_ifs <;> rfl
  have charge (n k : ℕ) (s : Unit) :
      (𝔼 x, charged (visit n k s x)) = (250000 : ℚ) / 30000000000 := by
    refine Eq.trans ?_ (below j)
    apply Finset.expect_congr rfl
    intro x _
    have hij : i < j := by decide +kernel
    unfold visit
    split_ifs <;> first | rfl | omega
  refine ⟨visit, ⟨?_, ?_⟩, ?_⟩
  · intro n _ k _ s _
    rw [Rates, issue n k s, charge n k s, RateForm.holds]
    decide +kernel
  · intro n _ k _ s _ x
    cases visit n k s x <;> trivial
  · intro v
    have h := v.rates 0 hn 0 hk () trivial
    rw [Rates, issue 0 0 (), charge 0 0 (), RateForm.holds] at h
    exact (by decide +kernel : ¬ 1/120000 ≤ (249997 : ℚ) / 30000000000) h.1

#print axioms absolute_not_envelope
end Alias29.SignRetry
