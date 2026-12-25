import HonestRetryTape
import HonestAbsoluteRetry

/-! Bound failure on a fresh tape from local rates, allowing them to vary
with the counters and state. Both rate conditions use the same induction
on the tape. A cache hit that spends no rejection slot counts as a skip. -/

namespace Alias29.SignRetry
open scoped BigOperators
open Short2755.Primary.RootGame.RetryBudget (R D loss step perRequest25)
open Short2755.Primary.RootGame.RetryBudget.Absolute
  (extremal extremal_lower extremal_bounds slots_iff slots_iff_395 ratio)
variable {S A : Type}

def issued : Decision S → ℚ
  | .issue => 1
  | _ => 0

def charged : Decision S → ℚ
  | .skip _ => 0
  | _ => 1

inductive RateForm where
  | envelope
  | absolute

/-- Write a for issue mass and b for issue plus retry mass.
Skip mass is 1 − b and retry mass is b − a. -/
def RateForm.holds (form : RateForm) (a b : ℚ) : Prop :=
  match form with
  | .envelope => 1/120000 ≤ a ∧ b - a ≤ b * D
  | .absolute => 1 - b ≤ R ∧ b - a ≤ 1/10^10

variable [Fintype A] (visit : Visit S A)

def Rates (n k : Nat) (s : S) (form : RateForm := .envelope) : Prop :=
  form.holds (𝔼 x, issued (visit n k s x)) (𝔼 x, charged (visit n k s x))

/-- Only require the rates on the invariant and within the starting fuel
and slot limits. State transitions can retain information about past draws. -/
structure Valid (safe : S → Prop) (fuel slots : Nat) (form : RateForm := .envelope) : Prop where
  rates : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → Rates visit n k s form
  next : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → ∀ x,
    match visit n k s x with
    | .issue => True
    | .skip t | .retry t => safe t

def skipped : Decision S → ℚ
  | .skip _ => 1
  | _ => 0

def retried : Decision S → ℚ
  | .retry _ => 1
  | _ => 0

variable [Nonempty A] {visit : Visit S A} {safe : S → Prop} {fuel slots : Nat}
    {form : RateForm}

/-- A direct constructor from the two absolute masses of each frame. -/
theorem Valid.of_absolute
    (skip : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → (𝔼 x, skipped (visit n k s x)) ≤ 1 - 1/120000)
    (retry : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → (𝔼 x, retried (visit n k s x)) ≤ 1/10^10)
    (next : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → ∀ x,
      match visit n k s x with
      | .issue => True
      | .skip t | .retry t => safe t) :
    Valid visit safe fuel slots .absolute := by
  refine ⟨?_, next⟩
  intro n hn k hk s hs
  have eq₁ (d : Decision S) : skipped d = 1 - charged d := by
    cases d <;> simp [skipped, charged]
  have eq₂ (d : Decision S) : retried d = charged d - issued d := by
    cases d <;> simp [retried, charged, issued]
  have a := skip n hn k hk s hs
  have b := retry n hn k hk s hs
  simp only [eq₁, eq₂, Finset.expect_sub_distrib, Fintype.expect_const] at a b
  exact ⟨a,b⟩

omit [Nonempty A] in
/-- The absolute bounds already imply the envelope's ratio condition.
Only its issue floor remains to be checked for a literal conversion. -/
theorem Valid.envelope_iff (v : Valid visit safe fuel slots .absolute) :
    Valid visit safe fuel slots ↔
      ∀ n < fuel, ∀ k < slots, ∀ s, safe s → 1/120000 ≤ 𝔼 x, issued (visit n k s x) := by
  refine ⟨fun h n hn k hk s hs => (h.rates n hn k hk s hs).1, fun h => ⟨?_, v.next⟩⟩
  intro n hn k hk s hs
  have rates := v.rates n hn k hk s hs
  have skip := rates.1
  unfold R at skip
  have b : 1/120000 ≤ 𝔼 x, charged (visit n k s x) := by linarith only [skip]
  exact ⟨h n hn k hk s hs, rates.2.trans
    ((by decide +kernel : (1:ℚ)/10^10 ≤ (1/120000)*D).trans
      (mul_le_mul_of_nonneg_right b (by decide +kernel)))⟩

/-- A single induction handles both tables. Each entry must dominate one
transition for every permitted pair of rates at that state. -/
theorem failure_le_table (v : Valid visit safe fuel slots form) (table : ℕ → ℕ → ℚ)
    (start : ∀ k, 1 ≤ table 0 k) (stop : ∀ n, 1 ≤ table n 0)
    (advance : ∀ n k a b, form.holds a b →
      (1-b) * table n (k+1) + (b-a) * table n k ≤ table (n+1) (k+1))
    (n k : Nat) (hn : n ≤ fuel) (hk : k ≤ slots) (s : S) (hs : safe s) :
    failure visit n k s ≤ table n k := by
  induction n generalizing k s with
  | zero => rw [zero_attempts]; exact start _
  | succ n ih =>
    cases k with
    | zero => rw [zero_slots]; exact stop _
    | succ k =>
      rw [split_head]
      refine le_trans ?_ (advance n k _ _ (v.rates n hn k hk s hs))
      rw [← Fintype.expect_const (ι := A) (1 : ℚ), ← Finset.expect_sub_distrib,
        ← Finset.expect_sub_distrib, Finset.expect_mul, Finset.expect_mul,
        ← Finset.expect_add_distrib]
      apply Finset.expect_le_expect
      intro x _
      have next := v.next n hn k hk s hs x
      cases h : visit n k s x with
      | issue => simp [issued, charged]
      | skip t =>
        rw [h] at next
        simpa [issued, charged] using ih (k+1) (by omega) hk t next
      | retry t =>
        rw [h] at next
        simpa [issued, charged] using ih k (by omega) (by omega) t next

theorem failure_le (v : Valid visit safe fuel slots) (n k : Nat)
    (hn : n ≤ fuel) (hk : k ≤ slots) (s : S) (hs : safe s) :
    failure visit n k s ≤ loss n k := by
  refine failure_le_table v loss ?_ ?_ (fun i j a b h => step i j a b h.1 h.2) n k hn hk s hs
  · intro j
    rw [loss, pow_zero]
    exact le_add_of_nonneg_right (pow_nonneg (by decide +kernel : 0 ≤ D) _)
  · intro i
    rw [loss, pow_zero]
    exact le_add_of_nonneg_left (pow_nonneg (by decide +kernel : 0 ≤ R) _)

/-- Compare the stateful tape with the fixed table saturating both
absolute bounds. No monotonicity of the state updates is needed. -/
theorem failure_le_absolute (v : Valid visit safe fuel slots .absolute) (s : S) (hs : safe s) :
    failure visit fuel slots s ≤ extremal fuel slots := by
  have pos (n k : Nat) : 0 ≤ extremal n k :=
    (pow_nonneg (by decide +kernel : 0 ≤ ratio) k).trans (extremal_lower n k)
  refine failure_le_table v extremal ?_ ?_ ?_ fuel slots le_rfl le_rfl s hs
  · intro j; rw [extremal]
  · intro i; cases i <;> rw [extremal]
  · intro n k a b h
    rw [extremal]
    exact add_le_add (mul_le_mul_of_nonneg_right h.1 (pos _ _))
      (mul_le_mul_of_nonneg_right h.2 (pos _ _))

theorem failure_tail_absolute (v : Valid visit safe fuel slots .absolute)
    (hn : 2^25 ≤ fuel) (hk : 25 ≤ slots) (s : S) (hs : safe s) :
    failure visit fuel slots s ≤ 1/2^395 :=
  (failure_le_absolute v s hs).trans ((slots_iff_395 hn slots).mpr hk extremal extremal_bounds)

theorem failure_tail_absolute24 (v : Valid visit safe fuel slots .absolute)
    (hn : 2^25 ≤ fuel) (hk : 24 ≤ slots) (s : S) (hs : safe s) :
    failure visit fuel slots s ≤ 1/2^389 :=
  (failure_le_absolute v s hs).trans ((slots_iff hn slots).mpr hk extremal extremal_bounds)

theorem failure_tail (v : Valid visit safe fuel slots form)
    (hn : 2^25 ≤ fuel) (hk : 26 ≤ slots) (s : S) (hs : safe s) :
    failure visit fuel slots s ≤ 1/2^389 := by
  cases form with
  | absolute => exact failure_tail_absolute24 v hn (by omega) s hs
  | envelope =>
    refine (failure_le v _ _ le_rfl le_rfl s hs).trans (le_trans ?_ perRequest25)
    exact add_le_add
      (pow_le_pow_of_le_one (by decide +kernel : 0 ≤ R) (by decide +kernel) hn)
      (pow_le_pow_of_le_one (by decide +kernel : 0 ≤ D) (by decide +kernel) hk)

#print axioms Valid.of_absolute
#print axioms Valid.envelope_iff
#print axioms failure_le_table
#print axioms failure_le
#print axioms failure_le_absolute
#print axioms failure_tail_absolute
#print axioms failure_tail_absolute24
#print axioms failure_tail
end Alias29.SignRetry
