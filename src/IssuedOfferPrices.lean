import IssuedOfferStrict
import RetryOfferPrices

/-! Section 3.3. Use the four strict search multipliers on issued draws.
For each layer, expose the fresh tape and average any remaining randomness.
Only the resulting prior exponential cost on issues needs the reward law.
No test inside every group of equal prior costs is required. -/

namespace Alias29.SignRetry.PaidLoop.Allowance
open ShrincsGolf Alias29.Contest Finset
open Uniform2752.Bridge (strict)
open Uniform2752.CountScreen (newCT)
open Uniform2752.CarryPath (offered selected)
open Uniform2752.Offers (spent)
open Uniform2752.Offers.Issued (reward strict_bound)
open scoped BigOperators
noncomputable section
set_option autoImplicit false

variable {S A : Type} [Fintype A] {d : A → Decision S} {prior more : A → Nat}
    {v q : ℝ}

def weight (d : A → Decision S) (prior : A → Nat) (a : A) : ℝ :=
  (issued (d a) : ℝ) * blockRate BUDGET_SIGN ^ prior a

/-- The single weighted inequality needed for adding this scan. -/
def Factor (d : A → Decision S) (prior more : A → Nat) (q : ℝ) : Prop :=
  (𝔼 a, weight d prior a * blockRate BUDGET_SIGN ^ more a) ≤
    (𝔼 a, weight d prior a) * q

theorem Factor.add (step : Factor d prior more q) (pos : 0 ≤ q)
    (first : Quote d prior issued v) :
    Quote d (fun a => prior a + more a) issued (v*q) := by
  simp only [Quote, pow_add, ← mul_assoc]
  exact step.trans (mul_le_mul_of_nonneg_right first pos)

/-- The old per-cost test implies the weighted one, including when
there are no issues. The converse fails even on the strict tape. -/
theorem OnIssued.factor (step : OnIssued d prior more q) (pos : 0 ≤ q) :
    Factor d prior more q := by
  let p := 𝔼 a, (issued (d a) : ℝ)
  let u := 𝔼 a, weight d prior a
  by_cases h : p = 0
  · have nn (a : A) (_ : a ∈ univ) : 0 ≤ (issued (d a) : ℝ) := by
      cases d a <;> simp [issued]
    have zero (a : A) := (expect_eq_zero_iff_of_nonneg nn).mp h a (mem_univ a)
    simp [Factor, weight, zero]
  · have sharp : Quote d prior issued (u / p) := by
      change u ≤ p * (u / p)
      exact (mul_div_cancel₀ u h).symm.le
    have add := step.add pos sharp
    rw [Quote, ← mul_assoc, mul_div_cancel₀ u h] at add
    simpa only [Factor, u, weight, pow_add, ← mul_assoc] using add

abbrev Tape (i : Nat) := Fin (strict.O i) → BitVec 256

/-- For this layer represent a uniform signing draw by a context,
a fresh offer tape and auxiliary randomness. The context fixes the
requested carry. On issues the scan charges at most one block per offer.

After averaging over the auxiliary randomness, the prior price times
the issue indicator must be a reward of the accepted answer, zero on
exhaustion. Its mean on passing answers cannot increase with delay. -/
structure ScanLaw (d : A → Decision S) (prior more : A → Nat) (i : Nat)
    (C B : Type) [Fintype C] [Fintype B] where
  request : C → Fin (newCT i)
  draw : C → Tape i → B → A
  uniform : ∀ f : A → ℝ, (𝔼 x, 𝔼 t, 𝔼 b, f (draw x t b)) = 𝔼 a, f a
  cost : ∀ x t b, d (draw x t b) = .issue →
    more (draw x t b) ≤ spent (offered i (request x)) (selected i (request x)) (strict.O i) 14 t
  law : ∀ x, ∃ w, Uniform2752.Offers.Issued.Valid (selected i (request x)) w ∧ ∀ t,
    (𝔼 b, weight d prior (draw x t b)) =
      reward (offered i (request x)) (selected i (request x)) w (strict.O i) 14 t

theorem ScanLaw.factor {i : Nat} {C B : Type} [Fintype C] [Fintype B]
    (model : ScanLaw d prior more i C B) (hi : i < 4) :
    Factor d prior more (multiplier i) := by
  rw [Factor, ← model.uniform, ← model.uniform (weight d prior), expect_mul]
  refine expect_le_expect fun x _ => ?_
  obtain ⟨w, good, law⟩ := model.law x
  rw [mul_comm, multiplier]
  simp_rw [law]
  refine le_trans ?_ (strict_bound hi (model.request x).isLt good (strict.O i) 14)
  refine expect_le_expect fun t _ => ?_
  rw [← law, expect_mul]
  refine expect_le_expect fun b _ => ?_
  cases h : d (model.draw x t b) with
  | skip | retry => simp [weight, h, issued]
  | issue =>
    refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (blockRate_one _)
      (model.cost x t b h)) ?_
    simp only [weight, h, issued, Rat.cast_one, one_mul]
    exact pow_nonneg (zero_le_one.trans (blockRate_one _)) _

/-- Each search may have its own context and table representation.
All four account for the same original distribution and issue event. -/
theorem issue_price_of_scans {base : A → Nat} {offers : Nat → A → Nat} {n : Nat}
    {C B : Nat → Type} [∀ i, Fintype (C i)] [∀ i, Fintype (B i)]
    (first : Quote d base issued (blockRate BUDGET_SIGN ^ n))
    (each : ∀ i, i < 4 → ScanLaw d (cumulative base offers i) (offers i) i (C i) (B i)) :
    Quote d (cumulative base offers 4) issued
      ((strictOffers : ℝ) * blockRate BUDGET_SIGN ^ n) := by
  have pos (i : Nat) : 0 ≤ multiplier i := by unfold multiplier; positivity
  have step (i : Nat) (hi : i < 4) := (each i hi).factor hi
  have h := (step 3 (by decide)).add (pos _) ((step 2 (by decide)).add (pos _)
    ((step 1 (by decide)).add (pos _) ((step 0 (by decide)).add (pos _) first)))
  rw [show (strictOffers : ℝ) * blockRate BUDGET_SIGN ^ n =
      blockRate BUDGET_SIGN ^ n * multiplier 0 * multiplier 1 * multiplier 2 * multiplier 3 by
    unfold strictOffers multiplier; dsimp only; push_cast; ring]
  exact h

#print axioms Factor.add
#print axioms OnIssued.factor
#print axioms ScanLaw.factor
#print axioms issue_price_of_scans
end
end Alias29.SignRetry.PaidLoop.Allowance
