import Uniform2754OrderedGapJoin
namespace Uniform2754.Small.Packed.Columns
open Finset Alias29.Radix
noncomputable section
set_option maxHeartbeats 800000


def piece (X j l : ℕ) :=
  ((X >>> (256*j)) &&& ((1 <<< (256*l))-1)) % (base-1)

theorem piece_mod (X j l : ℕ) :
    piece X j l = (∑ i ∈ range l, limb base X (j+i)) % (base-1) := by
  unfold piece
  rw [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,
    pow_mul,pow_mul]
  change (X / base^j % base^l) % (base-1) = _
  induction l with
  | zero => simp [Nat.mod_one]
  | succ l ih =>
    have z := Nat.mod_add_div (X / base^j % (base^l * base)) (base^l)
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,←pow_add] at z
    have one : base % (base-1) = 1 := by decide +kernel
    have pow : base^l % (base-1) = 1 := by
      rw [Nat.pow_mod,one,one_pow]
      decide +kernel
    rw [pow_succ,←z,sum_range_succ,Nat.add_mod,Nat.mul_mod,pow,one_mul,ih]
    rw [Nat.mod_mod,←Nat.add_mod]
    rfl

theorem piece_sum {N X Y j l : ℕ} (x : Room N X) (y : Room N Y)
    (hl : l ≤ 50) (hj : j+l ≤ N) :
    piece (X+Y) j l = ∑ i ∈ range l, limb base (X+Y) (j+i) := by
  have cap {a Z : ℕ} (h : Room N Z) (ha : a < N) : limb base Z a ≤ 625*2^240 := by
    obtain ⟨f,rfl,hf⟩ := h
    rw [limb,←field,extract _ (by decide +kernel : 0 < base) N f
      (fun i hi => lt_of_le_of_lt (hf i hi) (by decide +kernel)) a ha]
    exact hf a ha
  rw [piece_mod]
  apply Nat.mod_eq_of_lt
  have e (i : ℕ) (hi : i ∈ range l) :
      limb base (X+Y) (j+i) ≤ 625*2^240 + 625*2^240 := by
    have h : j+i < N := by have := mem_range.mp hi; omega
    rw [x.join y h]
    exact Nat.add_le_add (cap x h) (cap y h)
  refine lt_of_le_of_lt (sum_le_sum e) ?_
  rw [sum_const,card_range,smul_eq_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hl) (by decide +kernel)

#print axioms piece_sum
end
end Uniform2754.Small.Packed.Columns
