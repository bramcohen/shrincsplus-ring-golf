import Uniform2754IncompleteSideDigitVec
namespace Uniform2754.SideEval.Wide.RankColumn
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

/-- Check one packed table by recursively bisecting the interval and the literal. -/
def audit (f : ℕ → ℕ) (w : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, start, _, x => Nat.beq (f start) (x%2^w)
  | d+1, start, n, x =>
    let k := n/2
    if n ≤ 1 then Nat.beq (f start) (x%2^w) else
      audit f w d start k (x%2^(k*w)) &&
      audit f w d (start+k) (n-k) (x/2^(k*w))

theorem auditEq {f : ℕ → ℕ} {w d start n x : ℕ}
    (depth : n ≤ 2^d) (ok : audit f w d start n x = true) (i : ℕ) (hi : i < n) :
    f (start+i) = digit w i x := by
  induction d generalizing start n x i with
  | zero =>
    rw [pow_zero] at depth
    rw [audit,Nat.beq_eq] at ok
    simpa [show i = 0 by omega,digit] using ok
  | succ d ih =>
    rw [pow_succ] at depth
    rw [audit] at ok
    split at ok
    · rw [Nat.beq_eq] at ok
      simpa [show i = 0 by omega,digit] using ok
    rw [Bool.and_eq_true] at ok
    by_cases lo : i < n/2
    · have h := ih (by omega) ok.1 i lo
      have e : n/2*w = i*w + (n/2-i)*w := by rw [←Nat.add_mul,Nat.add_sub_of_le lo.le]
      have dvd : 2^w ∣ (2:ℕ)^((n/2-i)*w) :=
        Nat.pow_dvd_pow _ (Nat.le_mul_of_pos_left _ (by omega))
      rw [digit,e,pow_add,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ dvd] at h
      exact h
    · have h := ih (by omega) ok.2 (i-n/2) (by omega)
      rw [show start+n/2+(i-n/2) = start+i by omega,digit,Nat.div_div_eq_div_mul,
        ←pow_add,←Nat.add_mul,Nat.add_sub_of_le (by omega : n/2 ≤ i)] at h
      exact h

#print axioms auditEq
end Uniform2754.SideEval.Wide.RankColumn
