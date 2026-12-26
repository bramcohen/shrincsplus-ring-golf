import OwnerIssuePrice
import RetryHistoryPrices

/-! Cover the issue event by the gate before tree work. The retry
rate prices the excess mass even for tree-dependent issuance. -/

namespace Uniform2752.TreeCost.Owner
open Trees Finset BigOperators ShrincsGolfCandidate.Match
open ShortCost (rate rate_bounds)
open ShrincsGolf Alias29.Contest Alias29.SignRetry
open Alias29.SignRetry.PaidLoop Alias29.SignRetry.PaidLoop.Allowance
open Uniform2752.Offers.Bounds (low high rates)
set_option autoImplicit false

variable {X P S : Type} [Fintype X] [Fintype P] {n b k j δ : ℕ} {o : Draw n}

def Selection (d : X → Decision S) (δ : ℕ) : Prop :=
  (𝔼 a, (charged (d a) : ℝ)) ≤ (𝔼 a, (issued (d a) : ℝ)) * rate ^ δ

private theorem selection_of_bounds {d : X → Decision S} {f c : ℝ}
    (floor : f ≤ (𝔼 a, (charged (d a) : ℝ)))
    (cap : (𝔼 a, (charged (d a) : ℝ)) - (𝔼 a, (issued (d a) : ℝ)) ≤ c)
    (h : f ≤ (f-c) * (low:ℝ)^δ) : Selection d δ := by
  have lo : 1 ≤ (low:ℝ)^δ := one_le_pow₀ (by norm_num [low])
  have na : 0 ≤ (𝔼 a, (issued (d a) : ℝ)) := by
    apply Finset.expect_nonneg
    intro a _
    cases d a <;> norm_num [issued]
  unfold Selection
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num [low]) rates.1 δ) na)
  have grow := mul_nonneg (sub_nonneg.mpr floor) (sub_nonneg.mpr lo)
  have cap' := mul_le_mul_of_nonneg_right cap (zero_le_one.trans lo)
  linarith only [grow, cap', h]

theorem selection_absolute {visit : Visit S X} {s : S}
    (r : Rates visit n k s .absolute) : Selection (visit n k s) 5 := by
  have cast (event : Decision S → ℚ) :
      (𝔼 a, (event (visit n k s a) : ℝ)) = ((𝔼 a, event (visit n k s a) : ℚ) : ℝ) := by
    simp [Finset.expect_eq_sum_div_card]
  apply selection_of_bounds (f := 1/120000) (c := 1/10^10)
  · rw [cast]
    have h := (Rat.cast_le (K := ℝ)).mpr r.1
    simp [Short2755.Primary.RootGame.RetryBudget.R] at h
    linarith
  · rw [cast, cast]
    simpa using (Rat.cast_le (K := ℝ)).mpr r.2
  · norm_num [low]

theorem selection_history [Nonempty X] {d : X → Decision S} {slots k : ℕ}
    (skip : (𝔼 a, (skipped (d a):ℝ)) ≤ 1 - nonSkip slots k)
    (retry : (𝔼 a, (retried (d a):ℝ)) ≤ retryCap slots k) : Selection d 1 := by
  apply selection_of_bounds (f := nonSkip slots k) (c := retryCap slots k)
  · have eq (a : X) : (skipped (d a):ℝ) = 1 - (charged (d a):ℝ) := by
      cases d a <;> simp [skipped,charged]
    simp only [eq, expect_sub_distrib, Fintype.expect_const] at skip
    linarith
  · have eq (a : X) : (retried (d a):ℝ) = (charged (d a):ℝ) - (issued (d a):ℝ) := by
      cases d a <;> simp [retried,charged,issued]
    simpa only [eq, expect_sub_distrib] using retry
  · unfold nonSkip retryCap
    split <;> norm_num [low]

theorem strict_issue_charged (price : StrictRoom o b (j + δ)) (x : Tape HT1.short) {K L M : ℕ}
    (hK : 2^119 ≤ K) (hL : 2^119 ≤ L) (hM : 2^119 ≤ M)
    (e : X ≃ P × o.Ω × (Regular.ht0Sample K).Ω × (HT1.experiment x L).Ω × (Regular.ht2Sample M).Ω)
    (d : X → Decision S) (prior : P → ℕ) (base : X → ℕ) (offers : ℕ → X → ℕ)
    (t u v w : X → ℕ)
    (ht : ∀ a, d a = .issue → t a ≤ n ∧ u a ≤ (JoinTails.widths 0).get 0 ∧
      v a ≤ (JoinTails.widths 1).get 0 ∧ w a ≤ (JoinTails.widths 2).get 0)
    (cover : ∀ a, d a = .issue → base a ≤ prior (e a).1 +
      blocks (o.work (t a) (e a).2.1) (u a) (v a) (w a)
      ((Regular.ht0Sample K).tape (e a).2.2.1)
      ((HT1.experiment x L).tape (e a).2.2.2.1)
      ((Regular.ht2Sample M).tape (e a).2.2.2.2))
    (chosen : ∀ a c, (e c).1 = (e a).1 → charged (d c) = charged (d a))
    (charge : Quote d (fun a => prior (e a).1) charged (rate ^ j))
    (mass : Selection d δ)
    {C B : ℕ → Type} [∀ i, Fintype (C i)] [∀ i, Fintype (B i)]
    (scans : ∀ i, i < 4 → ScanLaw d (cumulative base offers i) (offers i) i (C i) (B i)) :
    let issue := (strictOffers : ℝ) * rate ^ (j + δ + (b + 2302252))
    Quote d (cumulative base offers 4) issued issue ∧
    PaidLoop.Fits issue (rate ^ 2500000) value2752 := by
  classical
  let W (a : X) := (charged (d a):ℝ) * rate ^ prior (e a).1
  let useOnIssue (u : X → ℕ) (a : X) := if d a = .issue then u a else 0
  have hz := zero_le_one.trans rate_bounds.1
  refine strict_issue price x hK hL hM e W ?_ ?_
    (useOnIssue t) (useOnIssue u) (useOnIssue v) (useOnIssue w) ?_
    d (fun a => prior (e a).1) base offers ?_ ?_ ?_ scans
  · intro a
    exact mul_nonneg (by cases d a <;> norm_num [charged]) (pow_nonneg hz _)
  · intro a _ c he
    simp only [W, chosen a c he, he]
  · intro a _
    by_cases h : d a = .issue
    · simpa [useOnIssue,h] using ht a h
    · simp [useOnIssue,h]
  · intro a h
    simpa only [useOnIssue, if_pos h] using cover a h
  · intro a h
    simp [W,h,charged]
  · refine charge.trans ((mul_le_mul_of_nonneg_right mass (pow_nonneg hz j)).trans ?_)
    rw [mul_assoc, ← pow_add, Nat.add_comm δ j]

#print axioms selection_absolute
#print axioms selection_history
#print axioms strict_issue_charged
end Uniform2752.TreeCost.Owner
