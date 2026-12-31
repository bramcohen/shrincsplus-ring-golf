import Uniform2754ChainCompactFields

namespace Uniform2752ProductBorrow
open Uniform2754.ChainCompact Alias29.Radix
set_option autoImplicit false
set_option maxHeartbeats 1800000

def flags : Nat → Nat
  | 0 => 0
  | n+1 => 2^143 + 2^144 * flags n

def borrow (n A B : Nat) : Bool :=
  decide (A ≤ B) && decide (A &&& flags n = 0) &&
    decide ((B-A) &&& flags n = 0)

theorem flag_digit (n i : Nat) (hi : i < n) :
    unpack (2^144) (flags n) i = 2^143 := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [unpack, flags, Nat.add_mul_mod_self_left]
      decide
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [unpack, flags, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (by decide : (2:Nat)^143 < 2^144), Nat.zero_add]
      exact ih n (by omega)

theorem small (n x : Nat) (ok : x &&& flags n = 0) (i : Nat) (hi : i < n) :
    unpack (2^144) x i < 2^143 := by
  have h : fieldAt 144 x i &&& fieldAt 144 (flags n) i = 0 := by
    unfold fieldAt
    rw [← Nat.and_mod_two_pow, ← Nat.shiftRight_and_distrib, ok]
    simp
  rw [fieldAt_eq,fieldAt_eq,flag_digit n i hi] at h
  have bound : unpack (2^144) x i < 2^(143+1) := by
    rw [← fieldAt_eq]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  by_contra! hx
  have bit := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hx bound
  have bad := congrArg (fun v : Nat => v.testBit 143) h
  change (unpack (2^144) x i &&& 2^143).testBit 143 = false at bad
  rw [Nat.testBit_and,bit,show ((2:Nat)^143).testBit 143 = true by decide] at bad
  contradiction

theorem add_digit (A C i : Nat)
    (smallA : ∀ k ≤ i, unpack (2^144) A k < 2^143)
    (smallC : ∀ k ≤ i, unpack (2^144) C k < 2^143) :
    unpack (2^144) (A+C) i = unpack (2^144) A i + unpack (2^144) C i := by
  induction i generalizing A C with
  | zero =>
    have ha := smallA 0 le_rfl
    have hc := smallC 0 le_rfl
    simp only [unpack] at ha hc ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : A%2^144+C%2^144 < 2^144)]
  | succ i ih =>
    have ha := smallA 0 (Nat.zero_le _)
    have hc := smallC 0 (Nat.zero_le _)
    simp only [unpack] at ha hc
    have div : (A+C)/2^144 = A/2^144+C/2^144 := by omega
    rw [unpack,unpack,unpack,div]
    exact ih _ _ (fun k hk => smallA (k+1) (by omega)) (fun k hk => smallC (k+1) (by omega))

theorem borrow_le (n A B : Nat) (ok : borrow n A B = true)
    (i : Nat) (hi : i < n) :
    fieldAt 144 A i ≤ fieldAt 144 B i := by
  simp only [borrow,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨h,a⟩,c⟩ := ok
  have eq := add_digit A (B-A) i
    (fun k hk => small n A a k (by omega)) (fun k hk => small n (B-A) c k (by omega))
  rw [Nat.add_sub_of_le h] at eq
  rw [fieldAt_eq,fieldAt_eq,eq]
  exact Nat.le_add_right _ _

#print axioms flag_digit
#print axioms small
#print axioms add_digit
#print axioms borrow_le
end Uniform2752ProductBorrow
