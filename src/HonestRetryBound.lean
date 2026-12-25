import HonestRetryTape
import RetryBudget25

/-! Bound failure on a fresh tape from local rates, allowing them to vary
with the counters and state. This is the tight retry envelope. A cache hit
that spends no rejection slot counts as a skip. -/

namespace Alias29.SignRetry
open scoped BigOperators
open Short2755.Primary.RootGame.RetryBudget (R D loss step perRequest25)
variable {S A : Type}

def issued : Decision S → ℚ
  | .issue => 1
  | _ => 0

def charged : Decision S → ℚ
  | .skip _ => 0
  | _ => 1

variable [Fintype A] (visit : Visit S A)

/-- Among visits that issue or spend a slot, at most one in 32,768
spends a slot. The unconditional issue probability is at least 1/120,000. -/
def Rates (n k : Nat) (s : S) : Prop :=
  let a := 𝔼 x, issued (visit n k s x)
  let b := 𝔼 x, charged (visit n k s x)
  1/120000 ≤ a ∧ b - a ≤ b * D

/-- Only require the rates on the invariant and within the starting fuel
and slot limits. State transitions can retain information about past draws. -/
structure Valid (safe : S → Prop) (fuel slots : Nat) : Prop where
  rates : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → Rates visit n k s
  next : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → ∀ x,
    match visit n k s x with
    | .issue => True
    | .skip t | .retry t => safe t

variable [Nonempty A] {visit : Visit S A} {safe : S → Prop} {fuel slots : Nat}

theorem failure_le (v : Valid visit safe fuel slots) (n k : Nat)
    (hn : n ≤ fuel) (hk : k ≤ slots) (s : S) (hs : safe s) :
    failure visit n k s ≤ loss n k := by
  induction n generalizing k s with
  | zero =>
    rw [zero_attempts, loss, pow_zero]
    exact le_add_of_nonneg_right (pow_nonneg (by decide +kernel : 0 ≤ D) _)
  | succ n ih =>
    cases k with
    | zero =>
      rw [zero_slots, loss, pow_zero]
      exact le_add_of_nonneg_left (pow_nonneg (by decide +kernel : 0 ≤ R) _)
    | succ k =>
      obtain ⟨ha,hb⟩ := v.rates n hn k hk s hs
      rw [split_head]
      refine le_trans ?_ (step n k _ _ ha hb)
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

theorem failure_tail (v : Valid visit safe fuel slots)
    (hn : 2^25 ≤ fuel) (hk : 26 ≤ slots) (s : S) (hs : safe s) :
    failure visit fuel slots s ≤ 1/2^389 := by
  refine (failure_le v _ _ le_rfl le_rfl s hs).trans (le_trans ?_ perRequest25)
  exact add_le_add
    (pow_le_pow_of_le_one (by decide +kernel : 0 ≤ R) (by decide +kernel) hn)
    (pow_le_pow_of_le_one (by decide +kernel : 0 ≤ D) (by decide +kernel) hk)

#print axioms failure_le
#print axioms failure_tail
end Alias29.SignRetry
