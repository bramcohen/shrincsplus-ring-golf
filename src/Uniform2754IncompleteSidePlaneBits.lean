import Uniform2754IncompleteSidePlanes
import Uniform2754IncompleteSideWidePack

namespace Uniform2754.SideEval.Wide
set_option maxHeartbeats 1900000
variable {w n k i : ℕ} {f g : ℕ → ℕ}

theorem oneBit (x i : ℕ) : x &&& 2^i = (x / 2^i % 2)*2^i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.testBit_two_pow]
  have cases' : x / 2^i % 2 = 0 ∨ x / 2^i % 2 = 1 := by omega
  rcases cases' with e | e
  · rw [e,zero_mul]
    by_cases h : i = j
    · subst j
      simp [Nat.testBit_eq_decide_div_mod_eq,e]
    simp [h]
  rw [e,one_mul,Nat.testBit_two_pow]
  by_cases h : i = j
  · subst j
    simp [Nat.testBit_eq_decide_div_mod_eq,e]
  simp [h]

theorem shiftVec (i : ℕ) :
    vec w n f <<< i = vec w n (fun d => f d * 2^i) := by
  rw [Nat.shiftLeft_eq,mul_comm,times]
  exact same fun _ _ => mul_comm _ _

theorem laneBits (hi : i < w) (hf : ∀ d < n, f d < 2^w) :
    ((vec w n f >>> i) &&& ones w n) = vec w n (fun d => f d / 2^i % 2) := by
  have e : (vec w n f &&& (ones w n <<< i)) = vec w n (fun d => f d / 2^i % 2) <<< i := by
    rw [onesEq w n (by omega),shiftVec,shiftVec]
    simp only [one_mul]
    rw [band hf (fun _ _ => Nat.pow_lt_pow_right (by decide : 1 < 2) hi)]
    exact same fun _ _ => oneBit _ _
  have z := congrArg (fun t : ℕ => t >>> i) e
  simpa only [Nat.shiftRight_and_distrib,Nat.shiftLeft_shiftRight] using z

theorem selectLow (x y k : ℕ) (hx : x < 2^k) :
    x &&& ((2^k-1)*(y%2)) = x*(y%2) := by
  rcases (show y%2 = 0 ∨ y%2 = 1 by omega) with e|e
  · simp [e]
  rw [e,mul_one,mul_one,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hx]

theorem pieceEq (hi : i < w) (hk : k ≤ w) (hf : ∀ d < n, f d < 2^w)
    (hg : ∀ d < n, g d < 2^k) :
    piece w n k (vec w n f) (vec w n g) i =
      vec w n (fun d => g d * (f d / 2^i % 2) * 2^i) := by
  have pow : 2^k ≤ 2^w := Nat.pow_le_pow_right (by decide) hk
  have bound (d : ℕ) (_ : d < n) : (2^k-1)*(f d / 2^i % 2) < 2^w := by
    have h := Nat.mul_le_mul_left (2^k-1) (show f d / 2^i % 2 ≤ 1 by omega)
    have : 0 < (2:ℕ)^k := by positivity
    omega
  change (vec w n g &&& plane w n k (vec w n f) i) <<< i = _
  rw [plane,laneBits hi hf,show (1:ℕ) <<< k = 2^k by rw [Nat.shiftLeft_eq,one_mul],
    mul_comm _ (2^k-1),times,
    band (fun d hd => (hg d hd).trans_le pow) bound,shiftVec]
  apply same
  intro d hd
  rw [selectLow _ _ _ (hg d hd)]

theorem partialProduct {lo len : ℕ} (hlen : lo+len ≤ w) (hk : k ≤ w)
    (hf : ∀ d < n, f d < 2^w) (hg : ∀ d < n, g d < 2^k)
    (skip : ∀ d < n, f d % 2^lo = 0) :
    product w n k (vec w n f) (vec w n g) lo len =
      vec w n (fun d => g d * (f d % 2^(lo+len))) := by
  induction len with
  | zero =>
    have e : vec w n (fun d => g d * (f d % 2^(lo+0))) = vec w n (fun _ => 0) := by
      apply same
      intro d hd
      rw [Nat.add_zero,skip d hd,mul_zero]
    rw [e]
    simp [product,vec,Alias29.Radix.encode]
  | succ len ih =>
    rw [product]
    change product w n k (vec w n f) (vec w n g) lo len +
      piece w n k (vec w n f) (vec w n g) (lo+len) = _
    rw [ih (by omega),pieceEq (by omega) hk hf hg,plus]
    apply same
    intro d hd
    rw [show lo+(len+1) = lo+len+1 by omega,pow_succ,Nat.mod_mul]
    ring

theorem productEq {lo len : ℕ} (hlen : lo+len ≤ w) (hk : k ≤ w)
    (hf : ∀ d < n, f d < 2^(lo+len)) (hg : ∀ d < n, g d < 2^k)
    (skip : ∀ d < n, f d % 2^lo = 0) :
    product w n k (vec w n f) (vec w n g) lo len =
      vec w n (fun d => g d * f d) := by
  have bound (d) (hd : d < n) := (hf d hd).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) hlen)
  rw [partialProduct hlen hk bound hg skip]
  exact same fun d hd => by rw [Nat.mod_eq_of_lt (hf d hd)]

#print axioms productEq
end Uniform2754.SideEval.Wide
