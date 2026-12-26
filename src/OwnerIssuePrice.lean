import OwnerMenuBlocks
import IssuedOfferPrices

/-! Put the tree prices into the strict signing allowance. Issue
selection can depend on the samples. Its prior weight must have an
upper bound stable under replacement of those samples, and that upper
bound is charged against the actual issue probability. -/

namespace Uniform2752.TreeCost.Owner
open Trees Finset BigOperators ShrincsGolfCandidate.Match
open ShortCost (rate rate_bounds)
open ShrincsGolf Alias29.Contest Alias29.SignRetry
open Alias29.SignRetry.PaidLoop Alias29.SignRetry.PaidLoop.Allowance
set_option autoImplicit false

variable {X P S : Type} [Fintype X] [Fintype P] {n b k : ℕ} {o : Draw n}

/-- A tree price and room for k further non-offer blocks in the
constant continuation test with the four strict search multipliers. -/
def StrictRoom (o : Draw n) (b k : ℕ) : Prop :=
  o.Upper (fun _ => b) ∧ k + (b + 2302252) ≤ 2949350

/-- The remaining non-offer work on issue draws can use k blocks
in the exponent. The four scan laws, the 2,500,000 retry price and
the other hypotheses of the retry loop still need implementation proofs. -/
theorem strict_issue (price : StrictRoom o b k) (x : Tape HT1.short) {K L M : ℕ}
    (hK : 2^119 ≤ K) (hL : 2^119 ≤ L) (hM : 2^119 ≤ M)
    (e : X ≃ P × o.Ω × (Regular.ht0Sample K).Ω × (HT1.experiment x L).Ω × (Regular.ht2Sample M).Ω)
    (W : X → ℝ) (nn : ∀ a, 0 ≤ W a)
    (stable : ∀ a, W a ≠ 0 → ∀ c, (e c).1 = (e a).1 → W c = W a)
    (t u v w : X → ℕ)
    (ht : ∀ a, W a ≠ 0 → t a ≤ n ∧ u a ≤ (JoinTails.widths 0).get 0 ∧
      v a ≤ (JoinTails.widths 1).get 0 ∧ w a ≤ (JoinTails.widths 2).get 0)
    (d : X → Decision S) (prior base : X → ℕ) (offers : ℕ → X → ℕ)
    (cover : ∀ a, d a = .issue → base a ≤ prior a +
      blocks (o.work (t a) (e a).2.1) (u a) (v a) (w a)
      ((Regular.ht0Sample K).tape (e a).2.2.1)
      ((HT1.experiment x L).tape (e a).2.2.2.1)
      ((Regular.ht2Sample M).tape (e a).2.2.2.2))
    (major : ∀ a, d a = .issue → rate ^ prior a ≤ W a)
    (mean : (𝔼 a, W a) ≤ (𝔼 a, (issued (d a) : ℝ)) * rate ^ k)
    {C B : ℕ → Type} [∀ i, Fintype (C i)] [∀ i, Fintype (B i)]
    (scans : ∀ i, i < 4 → ScanLaw d (cumulative base offers i) (offers i) i (C i) (B i)) :
    let issue := (strictOffers : ℝ) * rate ^ (k + (b + 2302252))
    Quote d (cumulative base offers 4) issued issue ∧
    PaidLoop.Fits issue (rate ^ 2500000) value2752 := by
  refine ⟨issue_price_of_scans (n := k + (b + 2302252)) ?_ scans, (strict_iff _).mpr price.2⟩
  have h := weighted_blocks price.1 x hK hL hM e W nn stable t u v w ht
  have hz := zero_le_one.trans rate_bounds.1
  have he := h.trans (mul_le_mul_of_nonneg_right mean (pow_nonneg hz _))
  rw [mul_assoc (𝔼 a, (issued (d a) : ℝ)), ← pow_add] at he
  refine le_trans ?_ he
  apply ex_le_ex
  intro a
  cases hd : d a with
  | skip | retry =>
    simp only [issued, Rat.cast_zero, zero_mul]
    exact mul_nonneg (nn a) (pow_nonneg hz _)
  | issue =>
    simp only [issued, Rat.cast_one, one_mul]
    refine (pow_le_pow_right₀ rate_bounds.1 (cover a hd)).trans ?_
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (major a hd) (pow_nonneg hz _)

/-- Largest k in the strict test for each of the three menu prices. -/
theorem strict_rooms (k : ℕ) :
    (StrictRoom (top low16) 55834 k ↔ k ≤ 591264) ∧
    (StrictRoom (top low32) 58922 k ↔ k ≤ 588176) ∧
    (StrictRoom (top low64) 71338 k ↔ k ≤ 575760) := by
  simp only [StrictRoom, and_iff_right price16, and_iff_right price32, and_iff_right price64]
  omega

#print axioms strict_issue
#print axioms strict_rooms
end Uniform2752.TreeCost.Owner
