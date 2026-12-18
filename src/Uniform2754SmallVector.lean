import Alias29Radix
namespace Uniform2754.Small.Vector
open Finset Alias29.Radix
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
set_option exponentiation.threshold 200000
def B : ℕ := 2^1536
def H : ℕ := 2^1535
def pack (f : ℕ → ℕ) := encode B 66 f
def ones := (2^(1536*66)-1)/(B-1)
def guard := ones * H
def fits (x y : ℕ) := decide (((y + guard - x) &&& guard) = guard)

theorem add (f g : ℕ → ℕ) : pack f + pack g = pack (fun i => f i + g i) := by
  simp only [pack,encode,add_mul,sum_add_distrib]
theorem scale (a : ℕ) (f : ℕ → ℕ) : a * pack f = pack (fun i => a*f i) := by
  simp only [pack,encode,mul_sum,mul_assoc]
theorem congr (f g : ℕ → ℕ) (h : ∀ i < 66, f i = g i) : pack f = pack g := by
  unfold pack encode
  refine sum_congr rfl ?_
  intro i hi
  rw [h _ (mem_range.mp hi)]

theorem replicate (x : ℕ) : ones * x = pack (fun _ => x) := by
  have geom (n : ℕ) : (B-1)*encode B n (fun _ => 1) + 1 = B^n := by
    induction n with
    | zero => simp [encode]
    | succ n ih =>
      unfold encode at *
      rw [sum_range_succ,mul_add,one_mul,pow_succ',add_right_comm,ih]
      rw [←one_mul (B^n)]
      rw [one_mul,show B^n + (B-1)*B^n = (B-1+1)*B^n by ring]
      rw [Nat.sub_add_cancel (by decide)]
  have e : ones = pack (fun _ => 1) := by
    unfold ones pack
    rw [pow_mul,show (2:ℕ)^1536=B by rfl,←geom,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]
  rw [e,mul_comm,scale];simp

theorem bits (f : ℕ → ℕ) (hf : ∀ i < 66, f i < B) (i : ℕ) (hi : i < 66) :
    (pack f).testBit (1536*i+1535) = decide (H ≤ f i) := by
  have read (j z : ℕ) : unpack B z j = (z >>> (1536*j)) % B := by
    induction j generalizing z with
    | zero => simp [unpack]
    | succ j ih =>
      rw [unpack,ih,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
        Nat.mul_succ,add_comm (1536*j),pow_add];rfl
  have he : (pack f >>> (1536*i)) % B = f i := by
    rw [←read];exact extract B (by decide) 66 f hf _ hi
  have h := hf i hi
  have hx := congrArg (fun n : ℕ => n.testBit 1535) he
  unfold B at hx h
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight] at hx
  simp only [show 1535 < 1536 by decide,decide_true,Bool.true_and] at hx
  rw [hx,Nat.testBit_eq_decide_div_mod_eq]
  unfold H
  apply decide_eq_decide.mpr
  omega

theorem sound (f g : ℕ → ℕ) (hf : ∀ i < 66, f i < H) (hg : ∀ i < 66, g i < H)
    (ok : fits (pack f) (pack g) = true) (i : ℕ) (hi : i < 66) : f i ≤ g i := by
  let d := fun j => g j + H - f j
  have bound : ∀ j < 66, d j < B := by
    intro j hj
    have h := hg j hj
    unfold d; change _ < 2*H;omega
  have eq : pack g + guard - pack f = pack d := by
    have hh : pack g + guard = pack d + pack f := by
      rw [guard,replicate,add,add]
      apply congr
      intro j hj
      have h := hf j hj
      unfold d; omega
    rw [hh,Nat.add_sub_cancel]
  unfold fits at ok
  have a := of_decide_eq_true ok
  rw [eq] at a
  have b := congrArg (fun n : ℕ => n.testBit (1536*i+1535)) a
  rw [Nat.testBit_and,bits d bound i hi,guard,replicate,
      bits _ (by intros;exact show H < B by decide) i hi] at b
  simp only [le_refl,decide_true,Bool.and_true,decide_eq_true_eq] at b
  unfold d at b
  have := hf i hi
  omega
#print axioms sound
end Uniform2754.Small.Vector
