import Mathlib.Data.FinEnum
import HonestRetryExample

/-! Sharp fuel and rejection-slot choices for the two stateful retry
rules (CHECKLIST 3.2). Necessity uses actual visits on 256-bit words.
The statements quantify over every visit satisfying the indicated
local conditions. A particular signer may have stronger properties. -/

namespace Alias29.SignRetry
open scoped BigOperators
open Short2755.Primary.RootGame.RetryBudget (R D)
open Short2755.Primary.RootGame.RetryBudget.Absolute (continueRate block)
set_option exponentiation.threshold 512

/-- What the local rule alone guarantees on fresh 256-bit draws. -/
def Guaranteed (form : RateForm) (fuel slots : ℕ) (target : ℚ) : Prop :=
  ∀ {S : Type} (v : Visit S (BitVec 256)) (safe : S → Prop) (s : S),
    Valid v safe fuel slots form → safe s → failure v fuel slots s ≤ target

private theorem unit_step (v : Visit Unit (BitVec 256)) (n k : ℕ) :
    failure v (n+1) (k+1) () =
      (1 - 𝔼 x, charged (v n k () x)) * failure v n (k+1) () +
      ((𝔼 x, charged (v n k () x)) - 𝔼 x, issued (v n k () x)) * failure v n k () := by
  rw [split_head, ← Fintype.expect_const (ι := BitVec 256) (1 : ℚ),
    ← Finset.expect_sub_distrib, ← Finset.expect_sub_distrib,
    Finset.expect_mul, Finset.expect_mul, ← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro x _
  cases v n k () x <;> simp [issued, charged]

variable {form : RateForm} {fuel slots : ℕ} {target : ℚ}

/-- A product below one transition is below the full failure probability.
Use one factor for a long sequence of skips or the other for rejections. -/
private theorem lower (h : Guaranteed form fuel slots target)
    (i j : Fin (2^256)) (a b x y : ℚ) (hij : i ≤ j)
    (hi : (i.val : ℚ) / ↑(2^256 : ℕ) = a)
    (hj : (j.val : ℚ) / ↑(2^256 : ℕ) = b)
    (rates : form.holds a b) (hab : a ≤ b) (hb : b ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (step : x*y ≤ (1-b)*y + (b-a)) :
    x^fuel * y^slots ≤ target := by
  let e : BitVec 256 ≃ Fin (2^256) := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨v, counts⟩ := interval_visit e i j hij
  simp only [hi, hj] at counts
  have valid : Valid v (fun _ => True) fuel slots form := by
    constructor
    · intro n _ k _ s _
      rwa [Rates, (counts n k s).1, (counts n k s).2]
    · intro n _ k _ s _ w
      cases v n k s w <;> trivial
  suffices ∀ n k : ℕ, x^n * y^k ≤ failure v n k () from
    (this fuel slots).trans (h v _ () valid trivial)
  intro n
  induction n with
  | zero => intro k; rw [zero_attempts, pow_zero, one_mul]; exact pow_le_one₀ hy hy'
  | succ n ih =>
    intro k
    cases k with
    | zero => rw [zero_slots, pow_zero, mul_one]; exact pow_le_one₀ hx hx'
    | succ k =>
      rw [unit_step, (counts n k ()).1, (counts n k ()).2]
      calc
        _ = x^n * y^k * (x*y) := by rw [pow_succ, pow_succ]; ring
        _ ≤ x^n * y^k * ((1-b)*y + (b-a)) := mul_le_mul_of_nonneg_left step (by positivity)
        _ = (1-b) * (x^n * y^(k+1)) + (b-a) * (x^n * y^k) := by rw [pow_succ]; ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hb))
          (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hab))

/-- With exactly 2^240 issue words and no retries, the remaining
words all skip. This visit obeys either form regardless of slots. -/
private theorem skip_floor (h : Guaranteed form fuel slots target) :
    (65535/65536 : ℚ)^fuel ≤ target := by
  let i : Fin (2^256) := ⟨2^240, by decide +kernel⟩
  have rates : form.holds (1/65536) (1/65536) := by
    cases form <;> rw [RateForm.holds] <;> decide +kernel
  have bound := lower h i i _ _ (65535/65536) 1 le_rfl
    (by decide +kernel) (by decide +kernel) rates (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) le_rfl (by decide +kernel)
  simpa only [one_pow, mul_one] using bound

/-- Round the minimum charged count up and the maximum retry count
down. The retry fraction among charged words still exceeds 119/10^7. -/
private theorem absolute_floor (h : Guaranteed .absolute fuel slots target) :
    (119/10^7 : ℚ)^slots ≤ target := by
  let j : Fin (2^256) := ⟨2^256 / 120000 + 1, by decide +kernel⟩
  let i : Fin (2^256) := ⟨j.val - 2^256 / 10^10, by decide +kernel⟩
  rw [← one_mul ((119/10^7 : ℚ)^slots), ← one_pow fuel]
  refine lower h i j _ _ 1 _ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | decide +kernel | rw [RateForm.holds]; decide +kernel

/-- Charge exactly half the words, with a retry on a 1/32768 share. -/
private theorem envelope_floor (h : Guaranteed .envelope fuel slots target) :
    D^slots ≤ target := by
  let j : Fin (2^256) := ⟨2^255, by decide +kernel⟩
  let i : Fin (2^256) := ⟨2^255 - 2^240, by decide +kernel⟩
  rw [← one_mul (D^slots), ← one_pow fuel]
  refine lower h i j _ _ 1 _ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | decide +kernel | rw [RateForm.holds]; decide +kernel

/-- Bernoulli on blocks of 2048 keeps the large powers symbolic. -/
private theorem short_fuel : (1:ℚ)/2^384 < (65535/65536 : ℚ)^(2^24 : ℕ) := by
  have part : (31/32 : ℚ) ≤ (65535/65536 : ℚ)^2048 := by
    have b := one_add_mul_le_pow (show -2 ≤ (-1/65536 : ℚ) by decide +kernel) 2048
    rw [show (1:ℚ) + -1/65536 = 65535/65536 by decide +kernel] at b
    exact le_trans (by decide +kernel) b
  have chunk : (9/25 : ℚ) ≤ ((65535/65536 : ℚ)^2048)^32 :=
    le_trans (by decide +kernel) (pow_le_pow_left₀ (by decide +kernel) part 32)
  rw [show (2:ℕ)^24 = 2048 * 32 * 256 by decide +kernel, pow_mul, pow_mul]
  exact lt_of_lt_of_le (by decide +kernel) (pow_le_pow_left₀ (by decide +kernel) chunk 256)

/-- At most 2^24 attempts cannot suffice, for any slot count. -/
theorem Guaranteed.attempts (h : Guaranteed form fuel slots target) (small : target ≤ 1/2^384) :
    2^24 < fuel := by
  by_contra! short
  exact (not_le_of_gt short_fuel)
    ((pow_le_pow_of_le_one (by decide +kernel : 0 ≤ (65535/65536 : ℚ))
      (by decide +kernel) short).trans ((skip_floor h).trans small))

/-- At the stronger target the default envelope needs one more slot.
The attempt count is unchanged. -/
theorem failure_tail_envelope27 {S A : Type} [Fintype A] [Nonempty A]
    {v : Visit S A} {safe : S → Prop} (ok : Valid v safe fuel slots)
    (hn : 2^25 ≤ fuel) (hk : 27 ≤ slots) (s : S) (hs : safe s) :
    failure v fuel slots s ≤ 1/2^395 := by
  refine (failure_le ok _ _ le_rfl le_rfl s hs).trans (le_trans ?_
    (by decide +kernel : (17/50 : ℚ)^256 + D^27 ≤ 1/2^395))
  refine add_le_add ?_ (pow_le_pow_of_le_one (by decide +kernel) (by decide +kernel) hk)
  refine (pow_le_pow_of_le_one (by decide +kernel : 0 ≤ R) (by decide +kernel) hn).trans ?_
  refine (pow_le_pow_left₀ (by decide +kernel) (by decide +kernel : R ≤ continueRate) _).trans ?_
  rw [show (2:ℕ)^25 = 2048 * 64 * 256 by decide +kernel, pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (by decide +kernel) _) block _

private theorem criterion {t k : ℕ} {b : ℚ}
    (small : target ≤ 1/2^384) (hb : 0 ≤ b) (hb' : b ≤ 1) (short : target < b^k)
    (floor : Guaranteed form (2^t) slots target → b^slots ≤ target)
    (fits : 2^25 ≤ (2:ℕ)^t → k+1 ≤ slots → Guaranteed form (2^t) slots target) :
    Guaranteed form (2^t) slots target ↔ 25 ≤ t ∧ k+1 ≤ slots := by
  constructor
  · intro h
    constructor
    · have ht := h.attempts small
      exact Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ht)
    · by_contra! hslots
      exact (not_le_of_gt short) ((pow_le_pow_of_le_one hb hb' (by omega : slots ≤ k)).trans
        (floor h))
  · rintro ⟨ht, hk⟩
    exact fits (Nat.pow_le_pow_right (by decide) ht) hk

/-- Sharp among powers of two for fuel and all natural slot counts. -/
theorem guaranteed_389 (form : RateForm) (t slots : ℕ) :
    Guaranteed form (2^t) slots (1/2^389) ↔
      25 ≤ t ∧ (match form with | .absolute => 24 | .envelope => 26) ≤ slots := by
  cases form with
  | absolute =>
    exact criterion (k := 23) (b := 119/10^7) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) absolute_floor
      (fun hn hk _ _ _ s v hs => failure_tail_absolute24 v hn hk s hs)
  | envelope =>
    exact criterion (k := 25) (b := D) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) envelope_floor
      (fun hn hk _ _ _ s v hs => failure_tail v hn hk s hs)

theorem guaranteed_395 (form : RateForm) (t slots : ℕ) :
    Guaranteed form (2^t) slots (1/2^395) ↔
      25 ≤ t ∧ (match form with | .absolute => 25 | .envelope => 27) ≤ slots := by
  cases form with
  | absolute =>
    exact criterion (k := 24) (b := 119/10^7) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) absolute_floor
      (fun hn hk _ _ _ s v hs => failure_tail_absolute v hn hk s hs)
  | envelope =>
    exact criterion (k := 26) (b := D) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) envelope_floor
      (fun hn hk _ _ _ s v hs => failure_tail_envelope27 v hn hk s hs)

#print axioms Guaranteed.attempts
#print axioms failure_tail_envelope27
#print axioms guaranteed_389
#print axioms guaranteed_395
end Alias29.SignRetry
