import Uniform2752WalkGuardRoot
import Uniform2752WalkGuardSums

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §2.1 of the note Uniform2754WorkerThreeWalkGuard (the seed), single entries.
With `vv u q l k F = C(q,l)(u-1)^(q-l) * digit l k F * 2^192` and `dd u q = u^q * 2^500`, every root
entry at `g = c = G = C = 0` is at most `ceil (vv / dd)` (`root_le`), and an eligible one is at most
`vv / dd + 1`, or zero when it is rejected (`entry_le`). `acc_div_le` and `ceil_le` are the rounding
steps used when these are summed. -/
namespace WarmCore.Intake.Light
open Token
set_option exponentiation.threshold 65536

theorem acc_add (f g : Nat → Nat) (n : Nat) :
    accumulate (fun x => f x + g x) n = accumulate f n + accumulate g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [accumulate, accumulate, accumulate, ih]; omega

theorem acc_const (c n : Nat) : accumulate (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih => rw [accumulate, ih, Nat.add_mul, Nat.one_mul]

theorem add_div_le (a b d : Nat) (hd : 0 < d) : a / d + b / d ≤ (a + b) / d := by
  rw [Nat.le_div_iff_mul_le hd, Nat.add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self a d) (Nat.div_mul_le_self b d)

theorem acc_div_le (f : Nat → Nat) (d : Nat) (hd : 0 < d) (n : Nat) :
    accumulate (fun x => f x / d) n ≤ accumulate f n / d := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih =>
    rw [accumulate, accumulate]
    exact Nat.le_trans (Nat.add_le_add_right ih _) (add_div_le _ _ d hd)

theorem ceil_le (v d : Nat) (hd : 0 < d) : (v + (d-1)) / d ≤ v / d + 1 := by
  have h := Nat.add_div_right v hd
  exact Nat.le_trans (Nat.div_le_div_right (by omega)) (Nat.le_of_eq h)

def dd (u q : Nat) : Nat := u^q * 2^500

def wt (u q l : Nat) : Nat := comb q l * (u-1)^(q-l)

def vv (u q l k F : Nat) : Nat := wt u q l * digit l k F * 2^192

theorem dd_pos (u q : Nat) (hu : 1 ≤ u) : 0 < dd u q :=
  Nat.mul_pos (pow_pos (by omega) _) (Nat.two_pow_pos _)

theorem root_le (u q early late k i F : Nat) :
    root u q early late k i 0 0 F 0 0 ≤ (vv u q (k+i) k F + (dd u q - 1)) / dd u q := by
  unfold root Flow.start vv wt dd
  dsimp only
  split
  · exact Nat.zero_le _
  · try simp only []
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _

theorem entry_le (u q early late k i F : Nat) (hu : 1 ≤ u) :
    eligible (root u q early late) k i 0 0 F 0 0 ≤
      (if i < F ∨ root u q early late k i 0 0 F 0 0 = 0 then 0
        else vv u q (k+i) k F / dd u q + 1) := by
  by_cases h : i < F ∨ root u q early late k i 0 0 F 0 0 = 0
  · rw [if_pos h]
    rcases h with h | h
    · simp [eligible, h]
    · by_cases hi : i < F
      · simp [eligible, hi]
      · simp [eligible, hi, h]
  · rw [if_neg h]
    have hi : ¬ i < F := fun hi => h (Or.inl hi)
    have e : eligible (root u q early late) k i 0 0 F 0 0 = root u q early late k i 0 0 F 0 0 := by
      simp [eligible, hi]
    rw [e]
    exact Nat.le_trans (root_le u q early late k i F) (ceil_le _ _ (dd_pos u q hu))

#print axioms acc_div_le
#print axioms ceil_le
#print axioms root_le
#print axioms entry_le
end WarmCore.Intake.Light
