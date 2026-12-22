import Uniform2754OrderedGapBitSplit
namespace Uniform2754.Small.Packed.Columns
open Finset Alias29.Radix
noncomputable section
set_option maxHeartbeats 800000


def strip (X j N : ℕ) :=
  (X >>> (256*j)) &&& ((1 <<< (256*N))-1)

def repeatLane (N c : ℕ) :=
  ((base^N-1)/(base-1))*c

def reserveMask (N mask : ℕ) :=
  mask &&& repeatLane N (2^232-1)

theorem repeat_encode (N c : ℕ) : repeatLane N c = encode base N (fun _ => c) := by
  rw [repeatLane,←eval_ones _ _ (by decide +kernel : 1 < base)]
  simp only [ones,Polynomial.eval_finsetSum,Polynomial.eval_pow,Polynomial.eval_X,
    encode,sum_mul,mul_comm c]

theorem reserve_cap (N mask X j : ℕ) (hj : j < N) :
    limb base (X &&& reserveMask N mask) j < 2^232 := by
  have e : limb base (repeatLane N (2^232-1)) j = 2^232-1 := by
    rw [repeat_encode,limb,←field]
    exact extract _ (by decide +kernel) N (fun _ => 2^232-1)
      (fun _ _ => by decide +kernel) j hj
  rw [reserveMask,←Nat.and_assoc,Nat.and_comm]
  exact lt_of_le_of_lt (mask_le _ _ j) (e.trans_lt (by decide +kernel))

theorem strip_eq (X j N : ℕ) :
    strip X j N = encode base N (fun d => limb base X (j+d)) := by
  rw [strip,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,
    pow_mul,pow_mul]
  change X / base^j % base^N = _
  induction N with
  | zero => simp [encode,Nat.mod_one]
  | succ l ih =>
    have z := Nat.mod_add_div (X / base^j % (base^l * base)) (base^l)
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,←pow_add] at z
    rw [pow_succ,←z,ih,encode,encode,sum_range_succ,mul_comm (base^l)]
    rfl

theorem pool_strip {α : Type} (S : Finset α) (N : ℕ) (X j : α → ℕ)
    (hs : S.card ≤ 2^18)
    (fit : ∀ a ∈ S, ∀ d < N, limb base (X a) (j a+d) < 2^232)
    (i : ℕ) (hi : i < N) :
    limb base (∑ a ∈ S, strip (X a) (j a) N) i = ∑ a ∈ S, limb base (X a) (j a+i) := by
  have eq : (∑ a ∈ S, strip (X a) (j a) N) =
      encode base N (fun d => ∑ a ∈ S, limb base (X a) (j a+d)) := by
    simp only [strip_eq,encode,sum_mul]
    exact sum_comm
  rw [eq,limb,←field]
  apply extract _ (by decide +kernel) N _ _ i hi
  intro d hd
  refine lt_of_le_of_lt (sum_le_sum fun a ha => (fit a ha d hd).le) ?_
  rw [sum_const,smul_eq_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hs) (by decide +kernel)

#print axioms pool_strip
#print axioms reserve_cap
end
end Uniform2754.Small.Packed.Columns
