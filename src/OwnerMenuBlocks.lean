import OwnerMenuWeighted
import OwnerMenuBound
import Alt131
import VerificationStages
import Uniform2752ScreenCensus

/-! Convert the four traversal prices to a block allowance in the
one-block query model. Charge every WOTS chain once, grouped PRFs,
and the second tip hash on layers 1 and 2. Root offer callbacks,
other signing work and repeated traversals are separate. -/

namespace Uniform2752.TreeCost.Owner
open Trees Finset BigOperators ShrincsGolfCandidate.Match
open ShortCost (rate rate_bounds)
open Alias29.U2752 (VerifyPlan)
set_option autoImplicit false

/-- Count only reads of leaf entries. Their first hash is already
included in the parent charge in `calls`. -/
def tipReads : (p : Shape) → ℕ → Tape p → ℕ
  | .leaf _, t, _ => t
  | .join _ n _ a b, t, x =>
    let s := Pair.used (n+n) t x.1
    tipReads a ((s+1)/2) x.2.1 + tipReads b (s/2) x.2.2

def tipCap : Shape → ℕ
  | .leaf n => n
  | .join _ _ _ a b => tipCap a + tipCap b

theorem tipReads_le (p : Shape) (valid : p.valid = true)
    {t : ℕ} (ht : t ≤ p.out) (x : Tape p) : tipReads p t x ≤ tipCap p := by
  induction p generalizing t with
  | leaf => exact ht
  | join m n c a b left right =>
    simp only [Shape.valid, Bool.and_eq_true, beq_iff_eq] at valid
    have ha : a.out = n := valid.1.1.1.1.1.2
    have hb : b.out = n := valid.1.1.1.1.2
    have s : Pair.used (n+n) t x.1 ≤ n+n := (card_filter_le _ _).trans_eq (card_range _)
    rw [tipReads, tipCap]
    exact Nat.add_le_add (left valid.1.2 (by omega) _) (right valid.2 (by omega) _)

/-- Full chains and one PRF call per leaf plus one per group of up to 12. -/
def setup (i : ℕ) :=
  Alt131.N i * (∑ j, ((CountScreen.layer i).widths j - 1)) + Alt131.prf (Alt131.N i)

def extras (p : Shape) (i : Fin 4) (t : ℕ) (x : Tape p) :=
  setup i + (VerifyPlan.candidate.leaf i - 1) * tipReads p t x

theorem components :
    setup 0 = 570411 ∧ setup 1 = 917683 ∧ setup 2 = 570411 ∧
    tipCap ht1 = 2976 ∧ tipCap ht2 = 4096 ∧
    VerifyPlan.candidate.leaf 0 = 1 ∧ VerifyPlan.candidate.leaf 1 = 2 ∧
    VerifyPlan.candidate.leaf 2 = 2 := by decide +kernel

theorem extras_le {u v w : ℕ}
    (hv : v ≤ (JoinTails.widths 1).get 0) (hw : w ≤ (JoinTails.widths 2).get 0)
    (x : Tape ht0) (y : Tape ht1) (z : Tape ht2) :
    extras ht0 0 u x + extras ht1 1 v y + extras ht2 2 w z ≤ 2065577 := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := components
  have hy := tipReads_le ht1 (valid_ht 1) (t := v) (hv.trans_eq (out_ht 1).symm) y
  have hz := tipReads_le ht2 (valid_ht 2) (t := w) (hw.trans_eq (out_ht 2).symm) z
  simp only [extras, f, g, h, show (0 : Fin 4).val = 0 from rfl,
    show (1 : Fin 4).val = 1 from rfl, show (2 : Fin 4).val = 2 from rfl, a, b, c]
  omega

/-- Work for one traversal in the product model, including setup.
Each read of an internal entry costs one block. -/
def blocks (owner u v w : ℕ) (x : Tape ht0) (y : Tape ht1) (z : Tape ht2) :=
  owner + (calls ht0 u x + calls ht1 v y + calls ht2 w z) +
    (extras ht0 0 u x + extras ht1 1 v y + extras ht2 2 w z)

variable {X P : Type} [Fintype X] [Fintype P] {n b : ℕ} {o : Draw n}

/-- Apply to `price16`, `price32` and `price64` for 2,358,086, 2,361,174
and 2,373,590 blocks respectively. Only the first traversal is covered. -/
theorem weighted_blocks (price : o.Upper (fun _ => b)) (x : Tape HT1.short) {K L M : ℕ}
    (hK : 2^119 ≤ K) (hL : 2^119 ≤ L) (hM : 2^119 ≤ M)
    (e : X ≃ P × o.Ω × (Regular.ht0Sample K).Ω × (HT1.experiment x L).Ω × (Regular.ht2Sample M).Ω)
    (W : X → ℝ) (nn : ∀ a, 0 ≤ W a)
    (stable : ∀ a, W a ≠ 0 → ∀ c, (e c).1 = (e a).1 → W c = W a)
    (t u v w : X → ℕ)
    (ht : ∀ a, W a ≠ 0 → t a ≤ n ∧ u a ≤ (JoinTails.widths 0).get 0 ∧
      v a ≤ (JoinTails.widths 1).get 0 ∧ w a ≤ (JoinTails.widths 2).get 0) :
    (𝔼 a, W a * rate ^ blocks (o.work (t a) (e a).2.1) (u a) (v a) (w a)
      ((Regular.ht0Sample K).tape (e a).2.2.1)
      ((HT1.experiment x L).tape (e a).2.2.2.1)
      ((Regular.ht2Sample M).tape (e a).2.2.2.2)) ≤
    (𝔼 a, W a) * rate ^ (b + 2302252) := by
  have h := weighted_four price x hK hL hM e W nn stable t u v w ht
  have r := mul_le_mul_of_nonneg_right h
    (pow_nonneg (zero_le_one.trans rate_bounds.1) 2065577)
  rw [mul_assoc (𝔼 a, W a), ← pow_add, Nat.add_assoc b, expect_mul] at r
  refine le_trans ?_ r
  apply ex_le_ex
  intro a
  by_cases ha : W a = 0
  · simp [ha]
  rw [mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rate_bounds.1
    (Nat.add_le_add_left (extras_le (ht a ha).2.2.1 (ht a ha).2.2.2 _ _ _) _)) (nn a)

#print axioms weighted_blocks
#print axioms extras_le
end Uniform2752.TreeCost.Owner
