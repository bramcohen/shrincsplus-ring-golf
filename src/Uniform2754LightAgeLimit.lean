import Uniform2754ChainWarmProofTraceWildMath
import Uniform2754LightStateLimit

namespace WarmCore.Intake.Light
open Token
set_option exponentiation.threshold 65536

private theorem total_le (f : Nat → Nat) (n M : Nat)
    (h : ∀ i, i < n → f i ≤ M) : accumulate f n ≤ n*M := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih =>
    rw [accumulate, Nat.succ_mul]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

private theorem weight_le (q a b k i g c C : Nat)
    (hq : q ≤ 28) (hab : a+b ≤ 4096) (hc : c ≤ 28) (hC : C ≤ 1) :
    a^c * ((1+4*1)^C * ((1+2*1)^(c-C) * (a+b*1)^(q-(k+i+g+c)))) ≤
      5 * 3^28 * 4096^28 := by
  rw [Nat.mul_one b, ← Nat.mul_assoc ((1+4*1)^C), ← Nat.mul_assoc,
      Nat.mul_comm (a^c), Nat.mul_assoc]
  apply Nat.mul_le_mul
  · exact Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0 < 5) hC)
      (Nat.pow_le_pow_right (by decide : 0 < 3) (show c-C ≤ 28 by omega))
  · apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : a ≤ 4096) c)
      (Nat.pow_le_pow_left hab _))
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem age_guard_lt (s : Setup) (n a b k i g F G : Nat)
    (hq : s.q ≤ 28) (hab : a+b ≤ 4096) :
    foldAge (s.state (n+1)) s.q a b 1 k i g F G < large := by
  let M := 2^524 * (5 * 3^28 * 4096^28)
  unfold foldAge
  refine Nat.lt_of_le_of_lt (total_le _ _ (2*M) ?_) ?_
  · intro c hc
    refine Nat.le_trans (total_le _ _ M ?_) (Nat.mul_le_mul_right M (by omega))
    intro C hC
    exact Nat.mul_le_mul (Nat.le_of_lt (state_succ_lt s n k i g c F G C))
      (weight_le s.q a b k i g c C hq hab (by omega) (by omega))
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : s.q-(k+i+g)+1 ≤ 29))
      (by unfold M large; decide +kernel)

#print axioms age_guard_lt
end WarmCore.Intake.Light
