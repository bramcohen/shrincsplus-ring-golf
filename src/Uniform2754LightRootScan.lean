import Uniform2754LightStartZero

/-! UNTESTED. The folded age sum of the initial occupancy on the root rows `g = G = 0` has one nonzero term, `c = C = 0`,
for every radix `R`: `foldAge (start ..) q a b R k i 0 F 0 = start .. k i 0 0 F 0 0 * (a + b*R)^(q-(k+i))`. Both sums are
cut to their first term by `accumulate_first`, because `start` is zero for `c != 0` and for `C != 0`. No `sorry`. -/
namespace WarmCore.Intake.Flow
open Token

theorem accumulate_first (f : Nat → Nat) (n : Nat) (h : ∀ j, 0 < j → f j = 0) :
    WarmCore.Token.accumulate f (n+1) = f 0 := by
  induction n with
  | zero =>
    show WarmCore.Token.accumulate f 0 + f 0 = f 0
    show 0 + f 0 = f 0
    exact Nat.zero_add _
  | succ n ih =>
    show WarmCore.Token.accumulate f (n+1) + f (n+1) = f 0
    rw [ih, h (n+1) (Nat.succ_pos n), Nat.add_zero]

theorem foldAge_start_scan (r : Nat → Nat → Nat → Nat) (u q early late a b R k i F : Nat) :
    WarmCore.Intake.foldAge (start r u q early late) q a b R k i 0 F 0 =
      start r u q early late k i 0 0 F 0 0 * (a + b*R)^(q-(k+i)) := by
  unfold WarmCore.Intake.foldAge
  have outer : ∀ c, 0 < c →
      WarmCore.Token.accumulate (fun C => start r u q early late k i 0 c F 0 C *
        (a^c * ((1+4*R)^C * ((1+2*R)^(c-C) * (a+b*R)^(q-(k+i+0+c)))))) (min c 1+1) = 0 := by
    intro c hc
    apply accumulate_eq_zero_of
    intro C
    rw [start_zero_of r u q early late k i 0 c F 0 C (Or.inr (Or.inl (by omega))), Nat.zero_mul]
  rw [accumulate_first _ _ outer]
  have inner : ∀ C, 0 < C →
      start r u q early late k i 0 0 F 0 C *
        (a^0 * ((1+4*R)^C * ((1+2*R)^(0-C) * (a+b*R)^(q-(k+i+0+0))))) = 0 := by
    intro C hC
    rw [start_zero_of r u q early late k i 0 0 F 0 C (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))), Nat.zero_mul]
  rw [accumulate_first _ _ inner]
  simp

#print axioms accumulate_first
#print axioms foldAge_start_scan
end WarmCore.Intake.Flow
