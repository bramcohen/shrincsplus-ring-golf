import Alias29ContactsPairGather

namespace RetainRankAxes2752
open Alias29.FastRows Alias29.PairLite
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem onRange (f g : Nat → Int) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, total, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem scale (c : Int) (f : Nat → Int) (n : Nat) :
    c * total f n = total (fun i => c * f i) n := by
  induction n with
  | zero => exact Int.mul_zero _
  | succ n ih => rw [total, Int.mul_add, ih]; rfl

theorem splitAt (f : Nat → Int) (a b : Nat) :
    total f (a+b) = total f a + total (fun i => f (a+i)) b := by
  induction b with
  | zero => simp [total]
  | succ b ih => rw [← Nat.add_assoc, total, ih, Int.add_assoc]; rfl

def axis (b : Nat) (d : Bool) (f : Nat → Int) :=
  let n := min 10 (cap b+1)
  let low := total f n
  if d then low else total (fun i => f (n+i)) (10-n) - low

theorem axis_eq (b : Nat) (d : Bool) (f : Nat → Int) :
    axis b d f = total (fun i => signAxis d (decide (i ≤ cap b)) * f i) 10 := by
  let n := min 10 (cap b+1)
  let g := fun i => signAxis d (decide (i ≤ cap b)) * f i
  have lo : total g n = signAxis d true * total f n := by
    rw [scale]
    apply onRange
    intro i hi
    have h : i ≤ cap b := by unfold n at hi; omega
    simp only [g, decide_eq_true h]
  have hi : total (fun i => g (n+i)) (10-n) =
      signAxis d false * total (fun i => f (n+i)) (10-n) := by
    rw [scale]
    apply onRange
    intro i hi
    have h : ¬ n+i ≤ cap b := by unfold n at *; omega
    simp only [g, decide_eq_false h]
  have h := splitAt g n (10-n)
  rw [show n + (10-n) = 10 by unfold n; omega, lo, hi] at h
  refine Eq.trans ?_ h.symm
  cases d <;> simp [axis, signAxis, n] <;> omega

abbrev Charge := Nat → Nat → Nat → Nat → Int

def contract (b : Nat) (f : Charge) (d : Mask) :=
  axis b (d 0) fun x => axis b (d 1) fun y =>
    axis b (d 2) fun z => axis b (d 3) (f x y z)

theorem contract_eq (b : Nat) (f : Charge) (d : Mask) :
    contract b f d = total (fun x => total (fun y => total (fun z => total
      (fun w => calcOrient b d x y z w * f x y z w) 10) 10) 10) 10 := by
  simp only [contract, axis_eq, scale, calcOrient, Int.mul_assoc]

open Alias29.FastEnd (fastMass)

def charge (u b k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat) (m : Mask) : Charge :=
  fun x y z w =>
    let c := fastMass b x y z w
    if c = 0 then 0 else
    if 0 < k ∧ center b R x y z w = 0 then 0 else
    (c : Int) * calcTerm u b k n v R m x y z w

theorem charge_eq (u b k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat) (m : Mask)
    (x y z w : Nat) :
    charge u b k n v R m x y z w =
      (fastMass b x y z w : Int) * calcTerm u b k n v R m x y z w := by
  unfold charge
  dsimp only
  split
  next h => simp [h]
  split
  next h =>
    have hz : power k (center b R x y z w) = 0 := by
      rw [power, if_neg (Nat.ne_of_gt h.1), h.2, Nat.zero_pow h.1]
    simp [calcTerm, hz]
  next => rfl

def rank (u b k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat) (m d : Mask) :=
  contract b (charge u b k n v R m) d

theorem rank_eq (u b k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat) (m d : Mask) :
    rank u b k n v R m d = calcSum u b k n v R m d := by
  rw [rank, contract_eq, calcSum, totalCost]
  apply onRange; intro x _
  apply onRange; intro y _
  apply onRange; intro z _
  apply onRange; intro w _
  rw [charge_eq]
  by_cases h : fastMass b x y z w = 0
  · simp [h]
  by_cases g : calcOrient b d x y z w = 0
  · simp [g]
  simp only [if_neg h, if_neg g]
  exact Int.mul_left_comm _ _ _

end RetainRankAxes2752
