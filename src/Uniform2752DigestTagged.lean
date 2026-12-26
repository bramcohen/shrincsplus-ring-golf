import Uniform2752DigestRates

/-! The two acceptances of the candidate law (CandidateObligations item 1, clauses 1g and 1h).

Clause 1g.  `acceptance` (Uniform2752DigestCensus) is the selected acceptance: the chance that a
uniform 256-bit answer parses (`good`) and its token equals the mark of its packet; it carries K
and not T.  The tag-inclusive acceptance, the chance that the answer parses at all, had no name.
Here it is `tagged := 75723 * acceptance`, and
* `tagged_law`: `pr good = tagged`, unconditionally;
* `acceptance_of_tagged`: `acceptance = tagged / 75723`;
* `tagged_eq`: the closed form `2^81 * 39 * 135 * 255^15 * 16773 * 5713 * 75723 / 2^256`.
The proof counts: an answer parses exactly when it is selected under the constant mark of one
token (`good_split`), so summing `count` over the 75723 constant marks gives
`#good = 75723 * mass * copies` (`good_count`), and `chance (mass True) = acceptance`
(`chance_true`, from `law` and `accepted`).

Clause 1h.  The caps of `DigestRates` (`caps`: acceptance at most 1320465/10^11, reuse at most
683/10^16; `floor_le`: floor at least 123456/10^10 below 26 failures) are raw, unscaled probabilities
per uniform answer.  They are kept in those raw units here (`caps_raw`, with the tagged cap
`tagged <= 75723 * 1320465/10^11`).  `caps_scaled` is the explicit scaling: for any unit `u >= 0`,
every raw cap and floor multiplies through, `u * x <= u * c`.  No unit is chosen; which unit the
tables page means (CandidateLawMap, 1h "ambiguous") is a later instantiation of `u`.

Not here: clause 1f (starts, words, clocks), for which no definition was located.
Hypotheses: none, apart from `0 <= u` in `caps_scaled` (satisfied by `u = 1`, which recovers
`caps_raw`). -/
namespace Uniform2752.Digest
open Finset ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3500

/-- The tag-inclusive acceptance: the chance that a uniform answer parses, whatever its token. -/
def tagged : ℚ := 75723 * acceptance

theorem tagged_eq :
    tagged = (2^81 * 39 * 135 * 255^15 * 16773 * 5713 * 75723 : ℕ) / 2^256 := by
  decide +kernel

theorem acceptance_of_tagged : acceptance = tagged / 75723 := by
  unfold tagged
  ring

/-- Pointwise: an answer parses exactly when it is selected under the constant mark of one token. -/
theorem good_split (a : BitVec 256) :
    (if good a then (1 : ℕ) else 0) =
      ∑ t : Token, if selected (fun _ => t) (fun _ => True) a then (1 : ℕ) else 0 := by
  by_cases h : good a
  · have e (t : Token) : selected (fun _ => t) (fun _ => True) a ↔ (layout ⟨a, h⟩).2 = t := by
      by_cases c : (layout ⟨a, h⟩).2 = t <;> simp [selected, pick, h, c]
    simp only [h, if_true, e]
    rw [sum_ite_eq]
    simp
  · simp [h, selected, pick]

/-- A constant summed over the tokens.  Kept separate: the same rewrite inside `good_count`
sends the kernel into deep recursion. -/
theorem token_sum (x : ℕ) : (∑ _t : Token, x) = 75723 * x := by
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- The number of parsing answers: `75723` times the selected count. -/
theorem good_count :
    (∑ a : BitVec 256, if good a then (1 : ℕ) else 0) =
      75723 * (mass (fun _ => True) * copies) := by
  rw [sum_congr rfl (fun a _ => good_split a), sum_comm,
    sum_congr rfl (fun t _ => count (fun _ => t) (fun _ => True))]
  generalize mass (fun _ => True) * copies = x
  exact token_sum x

theorem chance_true : chance (mass (fun _ => True)) = acceptance := by
  have l := law (fun _ => (0 : Token)) (fun _ => True)
  rw [accepted] at l
  exact_mod_cast l.symm

theorem tagged_law : pr (fun a : BitVec 256 => good a) = (tagged : ℝ) := by
  have e := good_count
  rw [sum_boole, Nat.cast_id] at e
  have size : Fintype.card (BitVec 256) = 2^256 := by
    let f : BitVec 256 ≃ Fin (2^256) := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr f, Fintype.card_fin]
  rw [pr_card, e, size, tagged, ← chance_true, chance]
  push_cast
  ring

/-- The raw caps, in the units of `DigestRates` (probability per uniform answer). -/
theorem caps_raw :
    acceptance ≤ 1320465/10^11 ∧ reuse ≤ 683/10^16 ∧ tagged ≤ 75723 * (1320465/10^11) ∧
      ∀ j : ℕ, j < 26 → 123456/10^10 ≤ floor j := by
  refine ⟨caps.1, caps.2, ?_, fun j hj => floor_le hj⟩
  unfold tagged
  have h := caps.1
  linarith only [h]

/-- The explicit scaling of the raw caps by a unit `u >= 0`, with no unit chosen. -/
theorem caps_scaled (u : ℚ) (hu : 0 ≤ u) :
    u * acceptance ≤ u * (1320465/10^11) ∧ u * reuse ≤ u * (683/10^16) ∧
      u * tagged ≤ u * (75723 * (1320465/10^11)) ∧
      ∀ j : ℕ, j < 26 → u * (123456/10^10) ≤ u * floor j := by
  obtain ⟨a, r, t, f⟩ := caps_raw
  exact ⟨mul_le_mul_of_nonneg_left a hu, mul_le_mul_of_nonneg_left r hu,
    mul_le_mul_of_nonneg_left t hu, fun j hj => mul_le_mul_of_nonneg_left (f j hj) hu⟩

#print axioms tagged_eq
#print axioms acceptance_of_tagged
#print axioms good_split
#print axioms token_sum
#print axioms good_count
#print axioms chance_true
#print axioms tagged_law
#print axioms caps_raw
#print axioms caps_scaled
end
end Uniform2752.Digest
