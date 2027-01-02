import Uniform2754CallsRetry
import Alias29PortProb

/-!
One paid visit in physical order (`docs/reduction/FSOwnerImage2752.md` §5): four stages HT2, HT1,
HT0, owner (indices 3, 2, 1, 0), each drawing its own block, with the issue allowance 154 after the
owner. The stage interfaces `stagePrice` and `replay` compose to `paidPrice`.

* `Visit4`: the stage debits `dₖ` and outcomes `okₖ`, each a function of the blocks drawn so far,
  and the retry state `back`. `Visit4.attempt`: calls `body` (the reached debits, plus 154 on
  issue), retry unless all four succeed.
* `Visit4.Priced v A F u`: **stagePrice** at every reached stage, conditional on the earlier blocks:
  `𝔼 bₖ, R^dₖ · (if okₖ then x else u) ≤ Aₖ x + Fₖ u` for `1 ≤ x`.
* `Visit4.compose`: `𝔼 b, (v.attempt b).pay u ≤ chain A F X₀ u 3`, the chain
  `X ↦ Aₖ X + Fₖ u` from `X₀ ≥ R^154` (owner first), given the chain values are at least 1.
* `replay_price`: **replay** (always succeeds, debit ≤ hard, `R^hard ≤ Hₖ`) is a stage price with
  factors `(Hₖ, 0)`.
-/
set_option autoImplicit false

namespace Uniform2752.PhysVisit
open Uniform2754.Calls (R rate_one)
open Uniform2754.Calls.Retry (Attempt)
open Finset BigOperators ShrincsGolfCandidate.Match
noncomputable section

/-- **One stage**: a stage price lifts to any continuation bounded in conditional mean. -/
theorem stage {B T : Type} [Fintype B] [Fintype T] [Nonempty T] (d : B → ℕ) (ok : B → Bool)
    (G : B → T → ℝ) {X u A F : ℝ} (hG : ∀ b, ok b = true → (𝔼 t, G b t) ≤ X)
    (price : (𝔼 b, R ^ d b * (if ok b then X else u)) ≤ A * X + F * u) :
    (𝔼 p : B × T, R ^ d p.1 * (if ok p.1 then G p.1 p.2 else u)) ≤ A * X + F * u := by
  rw [ex_prod]
  refine le_trans (Finset.expect_le_expect fun b _ => ?_) price
  have r : 0 ≤ R ^ d b := pow_nonneg (zero_le_one.trans rate_one) _
  by_cases h : ok b = true
  · simp only [h, if_true]
    rw [← mul_expect]
    exact mul_le_mul_of_nonneg_left (hG b h) r
  · simp only [h, Bool.false_eq_true, if_false]
    rw [Finset.expect_const Finset.univ_nonempty]

/-- **Replay**: a stage that always succeeds with debit at most `hard` prices at `(Hₖ, 0)`. -/
theorem replay_price {B : Type} [Fintype B] [Nonempty B] (d : B → ℕ) (ok : B → Bool) {hard : ℕ}
    {Hk X u : ℝ} (hok : ∀ b, ok b = true) (hd : ∀ b, d b ≤ hard) (hH : R ^ hard ≤ Hk)
    (hX : 0 ≤ X) : (𝔼 b, R ^ d b * (if ok b then X else u)) ≤ Hk * X + 0 * u := by
  simp only [hok, if_true, zero_mul, add_zero]
  rw [← expect_mul]
  refine mul_le_mul_of_nonneg_right ?_ hX
  calc
    (𝔼 b, R ^ d b) ≤ 𝔼 _ : B, Hk :=
      Finset.expect_le_expect fun b _ => (pow_le_pow_right₀ rate_one (hd b)).trans hH
    _ = Hk := Finset.expect_const Finset.univ_nonempty _

/-- **One paid visit**, stages HT2 (3) to owner (0). -/
structure Visit4 (B3 B2 B1 B0 H : Type) where
  d3 : B3 → ℕ
  ok3 : B3 → Bool
  d2 : B3 → B2 → ℕ
  ok2 : B3 → B2 → Bool
  d1 : B3 → B2 → B1 → ℕ
  ok1 : B3 → B2 → B1 → Bool
  d0 : B3 → B2 → B1 → B0 → ℕ
  ok0 : B3 → B2 → B1 → B0 → Bool
  back : B3 × B2 × B1 × B0 → H

namespace Visit4
variable {B3 B2 B1 B0 H : Type} (v : Visit4 B3 B2 B1 B0 H)

/-- The debit body: the reached stage debits, and 154 on issue. -/
def body (q : B3 × B2 × B1 × B0) : ℕ :=
  v.d3 q.1 + if v.ok3 q.1 then v.d2 q.1 q.2.1 + if v.ok2 q.1 q.2.1 then
    v.d1 q.1 q.2.1 q.2.2.1 + if v.ok1 q.1 q.2.1 q.2.2.1 then
      v.d0 q.1 q.2.1 q.2.2.1 q.2.2.2 + if v.ok0 q.1 q.2.1 q.2.2.1 q.2.2.2 then 154 else 0
    else 0 else 0 else 0

def issued (q : B3 × B2 × B1 × B0) : Bool :=
  v.ok3 q.1 && v.ok2 q.1 q.2.1 && v.ok1 q.1 q.2.1 q.2.2.1 && v.ok0 q.1 q.2.1 q.2.2.1 q.2.2.2

def attempt (q : B3 × B2 × B1 × B0) : Attempt H :=
  ⟨v.body q, if v.issued q then none else some (v.back q)⟩

def n0 (u : ℝ) (b3 : B3) (b2 : B2) (b1 : B1) (b0 : B0) : ℝ :=
  R ^ v.d0 b3 b2 b1 b0 * (if v.ok0 b3 b2 b1 b0 then R ^ 154 else u)
def n1 (u : ℝ) (b3 : B3) (b2 : B2) (q : B1 × B0) : ℝ :=
  R ^ v.d1 b3 b2 q.1 * (if v.ok1 b3 b2 q.1 then v.n0 u b3 b2 q.1 q.2 else u)
def n2 (u : ℝ) (b3 : B3) (q : B2 × B1 × B0) : ℝ :=
  R ^ v.d2 b3 q.1 * (if v.ok2 b3 q.1 then v.n1 u b3 q.1 q.2 else u)
def n3 (u : ℝ) (q : B3 × B2 × B1 × B0) : ℝ :=
  R ^ v.d3 q.1 * (if v.ok3 q.1 then v.n2 u q.1 q.2 else u)

theorem pay_eq (u : ℝ) (q : B3 × B2 × B1 × B0) : (v.attempt q).pay (fun _ => u) = v.n3 u q := by
  obtain ⟨b3, b2, b1, b0⟩ := q
  simp only [attempt, Attempt.pay, body, issued, n3, n2, n1, n0]
  by_cases h3 : v.ok3 b3 = true <;> by_cases h2 : v.ok2 b3 b2 = true <;>
    by_cases h1 : v.ok1 b3 b2 b1 = true <;> by_cases h0 : v.ok0 b3 b2 b1 b0 = true <;>
    simp [h3, h2, h1, h0, pow_add, mul_assoc]

end Visit4

/-- The chain `X ↦ Aₖ X + Fₖ u` from `X₀`, owner first. -/
def chain (A F : ℕ → ℝ) (X₀ u : ℝ) : ℕ → ℝ
  | 0 => A 0 * X₀ + F 0 * u
  | k+1 => A (k+1) * chain A F X₀ u k + F (k+1) * u

namespace Visit4
variable {B3 B2 B1 B0 H : Type} [Fintype B3] [Fintype B2] [Fintype B1] [Fintype B0]
  [Nonempty B3] [Nonempty B2] [Nonempty B1] [Nonempty B0] (v : Visit4 B3 B2 B1 B0 H)

/-- **stagePrice** at each reached stage, given the earlier blocks. -/
structure Priced (A F : ℕ → ℝ) (u : ℝ) : Prop where
  s3 : ∀ X : ℝ, 1 ≤ X → (𝔼 b3, R ^ v.d3 b3 * (if v.ok3 b3 then X else u)) ≤ A 3 * X + F 3 * u
  s2 : ∀ b3, v.ok3 b3 = true → ∀ X : ℝ, 1 ≤ X →
    (𝔼 b2, R ^ v.d2 b3 b2 * (if v.ok2 b3 b2 then X else u)) ≤ A 2 * X + F 2 * u
  s1 : ∀ b3 b2, v.ok3 b3 = true → v.ok2 b3 b2 = true → ∀ X : ℝ, 1 ≤ X →
    (𝔼 b1, R ^ v.d1 b3 b2 b1 * (if v.ok1 b3 b2 b1 then X else u)) ≤ A 1 * X + F 1 * u
  s0 : ∀ b3 b2 b1, v.ok3 b3 = true → v.ok2 b3 b2 = true → v.ok1 b3 b2 b1 = true →
    ∀ X : ℝ, 1 ≤ X →
    (𝔼 b0, R ^ v.d0 b3 b2 b1 b0 * (if v.ok0 b3 b2 b1 b0 then X else u)) ≤ A 0 * X + F 0 * u

omit [Nonempty B3] in
/-- **paidPrice from stagePrice**: integrate the fresh continuations from the owner outwards. -/
theorem compose {A F : ℕ → ℝ} {u X₀ : ℝ} (hp : v.Priced A F u) (h154 : R ^ 154 ≤ X₀)
    (h0 : 1 ≤ X₀) (c0 : 1 ≤ chain A F X₀ u 0) (c1 : 1 ≤ chain A F X₀ u 1)
    (c2 : 1 ≤ chain A F X₀ u 2) :
    (𝔼 q, (v.attempt q).pay (fun _ => u)) ≤ chain A F X₀ u 3 := by
  rw [Finset.expect_congr rfl fun q _ => v.pay_eq u q]
  have l0 : ∀ b3 b2 b1, v.ok3 b3 = true → v.ok2 b3 b2 = true → v.ok1 b3 b2 b1 = true →
      (𝔼 b0, v.n0 u b3 b2 b1 b0) ≤ chain A F X₀ u 0 := by
    intro b3 b2 b1 o3 o2 o1
    refine le_trans (Finset.expect_le_expect fun b0 _ => ?_) (hp.s0 b3 b2 b1 o3 o2 o1 X₀ h0)
    unfold n0
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans rate_one) _)
    split
    · exact h154
    · exact le_rfl
  have l1 : ∀ b3 b2, v.ok3 b3 = true → v.ok2 b3 b2 = true →
      (𝔼 q, v.n1 u b3 b2 q) ≤ chain A F X₀ u 1 :=
    fun b3 b2 o3 o2 => stage _ _ (fun b1 b0 => v.n0 u b3 b2 b1 b0)
      (fun b1 o1 => l0 b3 b2 b1 o3 o2 o1) (hp.s1 b3 b2 o3 o2 _ c0)
  have l2 : ∀ b3, v.ok3 b3 = true → (𝔼 q, v.n2 u b3 q) ≤ chain A F X₀ u 2 :=
    fun b3 o3 => stage _ _ (fun b2 q => v.n1 u b3 b2 q)
      (fun b2 o2 => l1 b3 b2 o3 o2) (hp.s2 b3 o3 _ c1)
  exact stage _ _ (fun b3 q => v.n2 u b3 q) l2 (hp.s3 _ c2)

end Visit4

end
end Uniform2752.PhysVisit
