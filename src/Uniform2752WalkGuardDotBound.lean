import Uniform2754ChainWarmProofTraceLight

/-! Statement and proofs; built by the lead before landing. Core Lean only.

WalkGuard, §3.3 of the note Uniform2754WorkerThreeWalkGuard: from a bound on every term to
`Flow.enough`. If every product `W n t * A n t` with `t ≤ n ≤ l` is at most `B` then
`dot l W A ≤ (l+1)*((l+1)*B)` (`dot_le_const`); an `entries` value times a factor is at most twice a
bound on each `feed` times that factor (`entries_mul_le`); and a dot below `large - 2^500`
gives `Flow.enough` (`enough_of_dot`). -/
namespace WarmCore.Intake.Light
open Token

theorem acc_le_const (f : Nat → Nat) (B n : Nat) (h : ∀ j, j < n → f j ≤ B) :
    accumulate f n ≤ n * B := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih =>
    rw [accumulate]
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    have e : (n+1) * B = n * B + B := by rw [Nat.add_mul, Nat.one_mul]
    omega

theorem acc_mul_right (f : Nat → Nat) (m n : Nat) :
    accumulate (fun x => f x * m) n = accumulate f n * m := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih => rw [accumulate, accumulate, ih, Nat.add_mul]

theorem dot_le_const (l : Nat) (W A : WarmCore.Sheet) (B : Nat)
    (h : ∀ n, n ≤ l → ∀ t, t ≤ n → W n t * A n t ≤ B) :
    Intake.dot l W A ≤ (l+1) * ((l+1) * B) := by
  unfold Intake.dot
  have step : ∀ n, n < l+1 →
      accumulate (fun t => W n t * A n t) (n+1) ≤ (l+1) * B := by
    intro n hn
    have h1 := acc_le_const (fun t => W n t * A n t) B (n+1)
      (fun t ht => h n (by omega) t (by omega))
    exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (by omega))
  exact acc_le_const _ _ (l+1) step

theorem entries_mul_le (v : Intake.Samples) (l i g F G n t a B : Nat)
    (h : ∀ h', h' ≤ min t 1 → Intake.feed v l i g F G n t h' * a ≤ B) :
    Intake.entries v l i g F G n t * a ≤ 2 * B := by
  unfold Intake.entries
  rw [← acc_mul_right]
  have h1 := acc_le_const (fun x => Intake.feed v l i g F G n t x * a) B (min t 1 + 1)
    (fun j hj => h j (by omega))
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (by omega))

theorem enough_of_dot (V : Intake.Samples) (A : WarmCore.Cube) (l i g F G : Nat)
    (h : Intake.dot l (Intake.entries V l i g F G) (A l) + 2^500 ≤ large) :
    Flow.enough V A l i g F G = true := by
  unfold Flow.enough
  exact decide_eq_true h

#print axioms acc_le_const
#print axioms dot_le_const
#print axioms entries_mul_le
#print axioms enough_of_dot
end WarmCore.Intake.Light
