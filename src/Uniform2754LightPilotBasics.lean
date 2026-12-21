import Uniform2754LightMaskedCheck
/-!
UNTESTED (not built by the author).

Basic facts about the helper functions of the q16 kernel pilot (`every`, `sum`, `field`, `mask`), stated for copies of
the pilot definitions: `every_iff` turns the kernel Bool `every n p = true` into `∀ i < n, p i = true`; `sum_eq` says
the recursor sum is the `Finset` sum over `range n`; `field_eq` says `field v i w = v / 2^(i*w) % 2^w`, the lane digit
used by `LightMaskedCheck`.  No `sorry`.
-/
namespace Uniform2754.LightPilotBasics
open Finset

def every (n : Nat) (p : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i v => p i && v) n

def sum (n : Nat) (p : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i v => p i + v) n

def field (v i w : Nat) : Nat := (v >>> (i * w)) &&& Uniform2754.LightMaskedCheck.mask w

theorem every_iff (n : Nat) (p : Nat → Bool) : every n p = true ↔ ∀ i, i < n → p i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    have e : every (n + 1) p = (p n && every n p) := rfl
    rw [e, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact h2 i h
      · rw [h]; exact h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

theorem sum_eq (n : Nat) (p : Nat → Nat) : sum n p = ∑ i ∈ range n, p i := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    have e : sum (n + 1) p = p n + sum n p := rfl
    rw [e, ih, Finset.sum_range_succ, Nat.add_comm]

theorem field_eq (v i w : Nat) : field v i w = v / 2 ^ (i * w) % 2 ^ w := by
  unfold field Uniform2754.LightMaskedCheck.mask
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]

#print axioms every_iff
#print axioms sum_eq
#print axioms field_eq
end Uniform2754.LightPilotBasics
