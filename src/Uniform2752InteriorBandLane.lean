import Uniform2754IncompleteSideEligibility

/-! Guarded differences for the exact transport tables.
See InteriorTransportReuse2752, Parametric lane proof. -/
namespace Uniform2752InteriorBandLane
open Uniform2754.SideEval.Wide
set_option autoImplicit false
set_option maxHeartbeats 800000

def pair (w g x y : Nat) :=
  let d := g+x-y
  let t := d &&& g
  y + (d &&& (t - (t >>> w)))

variable {w n : Nat} {x y : Nat → Nat}

private theorem high (w a : Nat) :
    a &&& 2^w = if a.testBit w then 2^w else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_two_pow]
  by_cases h : i = w
  · subst i
    cases a.testBit w <;> simp
  split <;> simp [Ne.symm h]

private theorem flag {a b : Nat} (ha : a < 2^w) (hb : b < 2^w) :
    (2^w+a-b) &&& 2^w = 2^w * (if b ≤ a then 1 else 0) := by
  rw [high,Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : b ≤ a
  · have div : (2^w+a-b)/2^w = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    simp [div,h]
  · rw [Nat.div_eq_of_lt (show 2^w+a-b < 2^w by omega)]
    simp [h]

private theorem selectMax {a b : Nat} (ha : a < 2^w) (hb : b < 2^w) :
    b + ((2^w+a-b) &&& ((2^w-1)*(if b ≤ a then 1 else 0))) = max a b := by
  split
  · rename_i h
    rw [Nat.mul_one,Nat.and_two_pow_sub_one_eq_mod,
      show 2^w+a-b = (a-b)+2^w by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega),max_eq_left h]
    omega
  · rw [Nat.mul_zero,Nat.and_zero]
    omega

theorem pair_eq (hx : ∀ i < n, x i < 2^w) (hy : ∀ i < n, y i < 2^w) :
    pair w (vec (w+1) n (fun _ => 2^w)) (vec (w+1) n x) (vec (w+1) n y) =
      vec (w+1) n (fun i => max (x i) (y i)) := by
  let d := fun i => 2^w+x i-y i
  let c := fun i => if y i ≤ x i then 1 else 0
  have pos : 0 < (2:Nat)^w := by positivity
  have hd (i) (hi : i < n) : d i < 2^(w+1) := by
    have := hx i hi
    unfold d
    rw [pow_succ]
    omega
  have ht : vec (w+1) n d &&& vec (w+1) n (fun _ => 2^w) =
      2^w * vec (w+1) n c := by
    rw [band hd (by intros; rw [pow_succ]; omega),times]
    exact same fun i hi => flag (hx i hi) (hy i hi)
  have hm (i) (_ : i < n) : (2^w-1)*c i < 2^(w+1) := by
    rw [pow_succ]
    unfold c
    split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega
  unfold pair
  dsimp only
  rw [plus,minus (fun i hi => by have := hy i hi; omega)]
  change _ + (vec (w+1) n d &&& ((vec (w+1) n d &&& _) - ((vec (w+1) n d &&& _) >>> w))) = _
  rw [ht,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel_left _ pos,
    show 2^w * vec (w+1) n c - vec (w+1) n c = (2^w-1)*vec (w+1) n c by
      rw [Nat.sub_mul,one_mul],times,band hd hm,plus]
  exact same fun i hi => selectMax (hx i hi) (hy i hi)

#print axioms pair_eq
end Uniform2752InteriorBandLane
