import Uniform2754ChainWarmProofTraceLight

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §3.1 of the note Uniform2754WorkerThreeWalkGuard (the age guard), arithmetic part. For
`1 ≤ a` and `b ≤ 2a` every term of `foldAge W q a b 1 k i g F G` is at most `W k i g c F G C` times
`(5a)^p` with `p = q-(k+i+g)` (`term_le`), so the whole sum is at most `(5a)^p` times the sum of the
weights over `(c,C)` (`foldAge_le`). With `a ≤ 2016`, `p ≤ 28` and mass `< 2^192` this keeps the sum
below `2^1024` (`fit_bound`). Core Lean only. -/
namespace WarmCore.Intake.Light
open Token
set_option exponentiation.threshold 65536

theorem term_le (a b c C P : Nat) (ha : 1 ≤ a) (hb : b ≤ 2*a) (hC : C ≤ c) (hc : c ≤ P) :
    a^c * ((1+4*1)^C * ((1+2*1)^(c-C) * (a+b*1)^(P-c))) ≤ (5*a)^P := by
  have h1 : (1+4*1)^C * (1+2*1)^(c-C) ≤ 5^c := by
    calc (1+4*1)^C * (1+2*1)^(c-C) ≤ 5^C * 5^(c-C) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
      _ = 5^c := by rw [← Nat.pow_add]; congr 1; omega
  have h2 : (a+b*1)^(P-c) ≤ (5*a)^(P-c) := Nat.pow_le_pow_left (by omega) _
  have e : a^c * ((1+4*1)^C * ((1+2*1)^(c-C) * (a+b*1)^(P-c))) =
      a^c * ((1+4*1)^C * (1+2*1)^(c-C)) * (a+b*1)^(P-c) := by
    rw [← Nat.mul_assoc ((1+4*1)^C), ← Nat.mul_assoc]
  rw [e]
  calc a^c * ((1+4*1)^C * (1+2*1)^(c-C)) * (a+b*1)^(P-c)
      ≤ a^c * 5^c * (5*a)^(P-c) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    _ = (5*a)^c * (5*a)^(P-c) := by
        have h5 : a^c * 5^c = (5*a)^c := by rw [Nat.mul_pow, Nat.mul_comm]
        rw [h5]
    _ = (5*a)^P := by rw [← Nat.pow_add]; congr 1; omega

theorem accumulate_mul (f : Nat → Nat) (m n : Nat) :
    accumulate (fun x => f x * m) n = accumulate f n * m := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih => rw [accumulate, accumulate, ih, Nat.add_mul]

theorem accumulate_le {f g : Nat → Nat} (n : Nat) (h : ∀ j, j < n → f j ≤ g j) :
    accumulate f n ≤ accumulate g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [accumulate, accumulate]
    exact Nat.add_le_add (ih fun j hj => h j (by omega)) (h n (by omega))

theorem foldAge_le (W : Occupancy) (q a b k i g F G : Nat) (ha : 1 ≤ a) (hb : b ≤ 2*a) :
    foldAge W q a b 1 k i g F G ≤
      accumulate (fun c => accumulate (fun C => W k i g c F G C) (min c 1+1))
        (q-(k+i+g)+1) * (5*a)^(q-(k+i+g)) := by
  unfold foldAge
  rw [← accumulate_mul]
  apply accumulate_le
  intro c hc
  rw [← accumulate_mul]
  apply accumulate_le
  intro C hC
  have h := term_le a b c C (q-(k+i+g)) ha hb (by omega) (by omega)
  have e : q-(k+i+g+c) = q-(k+i+g)-c := by omega
  rw [e]
  exact Nat.mul_le_mul_left _ h

#print axioms term_le
#print axioms foldAge_le
end WarmCore.Intake.Light
