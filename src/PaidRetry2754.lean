import PaidRetryMoment
import Uniform2754Signing

/-! Instantiate the local retry inequalities with the older 2,754-byte
numerical certificate. The 2,752 profile needs its own price comparisons.
The proof charges compression blocks throughout. An estimate on calls
applies only after accounting for multi-block queries. -/

open ShrincsGolf Alias29.Contest
open Uniform2754.Signing (Uq z step signs exact_level moment_lt)
open scoped BigOperators
set_option autoImplicit false

namespace Alias29.SignRetry.PaidLoop
variable {S A : Type} [Fintype A]

/-- The certificate indexes slots already spent. The tape counts the
slots remaining, so after a retry the certificate advances one row. -/
noncomputable def value2754 (slots _ remaining : Nat) (_ : S) : ℝ := Uq (slots - remaining)

/-- The retry continuation uses the next row even for a shortened run. -/
theorem retry_row (slots n k : Nat) (hk : k < slots) (s : S) :
    continuation (value2754 slots) n k (.retry s) = (Uq (slots - (k+1) + 1) : ℝ) := by
  rw [continuation, value2754, show slots - k = slots - (k+1) + 1 by omega]

/-- The comparison with the old rational step is per draw distribution
at each safe state. It includes the price of the frame itself. -/
structure Local2754 (p : PaidLoop S A) (fuel slots : Nat) (safe : S → Prop) : Prop where
  cap : slots ≤ 26
  init : safe p.start
  next : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → ∀ a,
    match p.visit n k s a with
    | .issue => True
    | .skip t | .retry t => safe t
  price : ∀ n < fuel, ∀ k < slots, ∀ s, safe s →
    let j := slots - (k+1)
    p.stepPrice (value2754 slots) n k s ≤ (step j (Uq j) (Uq (j+1)) : ℝ)

variable {fuel slots : Nat}

theorem Local2754.bound {p : PaidLoop S A} {safe : S → Prop}
    (h : p.Local2754 fuel slots safe) : p.Bound fuel slots safe (value2754 slots) := by
  have cap := h.cap
  refine ⟨h.init, ?_, ?_, h.next, ?_⟩
  · intro k _ s _
    unfold value2754
    exact_mod_cast signs.2.1 (slots - k) (by omega)
  · intro n _ s _
    unfold value2754
    exact_mod_cast signs.2.1 (slots - 0) (by omega)
  · intro n hn k hk s hs
    refine (h.price n hn k hk s hs).trans ?_
    rw [value2754]
    exact Rat.cast_le.mpr (exact_level (slots - (k+1)) (by omega))

/-- Use any initial slot count up to 26. Early exhaustion leaves a
terminal cost of one in the exponential moment, covered by every row.
Setup, including the initial salt call, has its own allowance. -/
theorem moment2754 [Nonempty A] {X Pad Env : Type} [Fintype X] [Fintype Pad] [Nonempty Pad] [Fintype Env]
    (split : X × Pad ≃ Env × (Fin fuel → A)) (count : X → Nat)
    (loop : Env → PaidLoop S A) (safe : Env → S → Prop)
    (valid : ∀ y, (loop y).Local2754 fuel slots (safe y))
    (cover : ∀ x z, let (y,tape) := split (x,z)
      count x ≤ (loop y).setup + (loop y).blocks fuel slots (loop y).start tape)
    (setup : (𝔼 y, blockRate BUDGET_SIGN ^ (loop y).setup) ≤ (z 0 : ℝ) * Alt131.ZR) :
    (𝔼 x, blockRate BUDGET_SIGN ^ count x) ≤ (2 : ℝ)^16 := by
  refine moment_of_retry split count loop safe (fun _ => value2754 slots)
    (fun y => (valid y).bound) cover ?_
  simp only [value2754, Nat.sub_self, ← Finset.expect_mul]
  have h : 0 ≤ (Uq 0 : ℝ) := by exact_mod_cast zero_le_one.trans (signs.2.1 0 (by decide))
  refine (mul_le_mul_of_nonneg_right setup h).trans ?_
  exact_mod_cast moment_lt.le

#print axioms retry_row
#print axioms Local2754.bound
#print axioms moment2754
end Alias29.SignRetry.PaidLoop
