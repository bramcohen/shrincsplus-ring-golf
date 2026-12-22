import Uniform2754IncompleteSideWide
import Alias29Radix
namespace Uniform2754.SideEval.Wide
open Finset Alias29.Radix
set_option maxHeartbeats 1800000

def vec (w n : ℕ) (f : ℕ → ℕ) := encode (2^w) n f

variable {w n : ℕ} {f g : ℕ → ℕ}

theorem same (h : ∀ i < n, f i = g i) : vec w n f = vec w n g := by
  unfold vec encode
  refine sum_congr rfl fun i hi => ?_
  rw [h i (mem_range.mp hi)]

theorem plus : vec w n f + vec w n g = vec w n (fun i => f i + g i) := by
  simp only [vec,encode,add_mul,sum_add_distrib]

theorem times (a : ℕ) : a * vec w n f = vec w n (fun i => a*f i) := by
  simp only [vec,encode,mul_sum,mul_assoc]

theorem minus (h : ∀ i < n, g i ≤ f i) :
    vec w n f - vec w n g = vec w n (fun i => f i - g i) := by
  have e : vec w n (fun i => f i-g i) + vec w n g = vec w n f := by
    rw [plus]
    exact same fun i hi => Nat.sub_add_cancel (h i hi)
  exact Nat.sub_eq_of_eq_add e.symm

theorem head (w n : ℕ) (f : ℕ → ℕ) :
    vec w (n+1) f = 2^w * vec w n (fun i => f (i+1)) + f 0 := by
  unfold vec encode
  rw [sum_range_succ',mul_sum]
  simp only [pow_zero,mul_one,pow_succ]
  exact congrArg (· + f 0) (sum_congr rfl fun _ _ => by ring)

theorem band (hf : ∀ i < n, f i < 2^w) (hg : ∀ i < n, g i < 2^w) :
    vec w n f &&& vec w n g = vec w n (fun i => f i &&& g i) := by
  induction n generalizing f g with
  | zero => simp [vec,encode]
  | succ n ih =>
    rw [head,head,head]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and,Nat.testBit_two_pow_mul_add _ (hf 0 (by omega)),
      Nat.testBit_two_pow_mul_add _ (hg 0 (by omega)),
      Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ (hg 0 (by omega)))]
    split
    · exact (Nat.testBit_and ..).symm
    rw [←Nat.testBit_and,ih (fun i hi => hf (i+1) (by omega)) (fun i hi => hg (i+1) (by omega))]

theorem geom (w n : ℕ) :
    (2^w-1)*vec w n (fun _ => 1) + 1 = (2^w)^n := by
  have pos : 0 < (2:ℕ)^w := by positivity
  induction n with
  | zero => simp [vec,encode]
  | succ n ih =>
    rw [head,pow_succ',←ih]
    rw [mul_add,mul_one,mul_add,mul_one]
    have e : (2:ℕ)^w-1+1 = 2^w := by omega
    rw [add_assoc,e]
    ring

theorem onesEq (w n : ℕ) (hw : 0 < w) : ones w n = vec w n (fun _ => 1) := by
  have big : 0 < 2^w - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : (1:ℕ) < 2) hw.ne')
  unfold ones
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,mul_comm n w,pow_mul,←geom w n,
    Nat.add_sub_cancel,Nat.mul_div_cancel_left _ big]

theorem distancesEq (w n : ℕ) (hw : 0 < w) : distances w n = vec w n id := by
  have big : 0 < 2^w - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : (1:ℕ) < 2) hw.ne')
  have e (m : ℕ) : (2^w-1)*vec w m id + vec w m (fun _ => 1)*2^w = m*(2^w)^m := by
    induction m with
    | zero => simp [vec,encode]
    | succ m ih =>
      unfold vec encode at *
      rw [sum_range_succ,sum_range_succ]
      simp only [id_eq,one_mul] at ih ⊢
      have z : (2:ℕ)^w-1+1 = 2^w := by have := pow_pos (by decide : (0:ℕ) < 2) w; omega
      rw [mul_add,add_mul,add_add_add_comm,ih,pow_succ]
      generalize (2^w)^m = a
      have h' := congrArg (fun t => t*m*a) z
      nlinarith
  unfold distances
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,onesEq w n hw,mul_comm n w,pow_mul,←e n,
    Nat.add_sub_cancel,Nat.mul_div_cancel_left _ big]

#print axioms distancesEq
#print axioms band
#print axioms onesEq
end Uniform2754.SideEval.Wide
