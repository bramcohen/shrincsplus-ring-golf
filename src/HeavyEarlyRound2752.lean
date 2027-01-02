import HeavyEarlyShift2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Early

open LoadFamily

def zero : Prices := ⟨0,0,0⟩

def collect {A : Type} (xs : List A) (p : A → Prices) :=
  xs.foldr (fun x acc => (p x).add acc) zero

theorem linear_zero (r : Row) (t : ℕ) (s : State) (f : State → ℚ) :
    linear r t s zero f = 0 := by
  have e := linear_add r t s zero zero f
  rw [show zero.add zero = zero from rfl] at e
  exact (add_left_cancel ((add_zero _).trans e)).symm

theorem linear_collect {A : Type} (r : Row) (t : ℕ) (s : State)
    (xs : List A) (p : A → Prices) (f : State → ℚ) :
    linear r t s (collect xs p) f =
      (xs.map fun x => linear r t s (p x) f).sum := by
  induction xs with
  | nil => exact linear_zero r t s f
  | cons x xs ih =>
    change linear r t s ((p x).add (collect xs p)) f = _
    rw [linear_add,ih,List.map_cons,List.sum_cons]

def up (v : Move) (p : Prices) : Prices :=
  let g := fun x => ceilDiv (v.weight*x) (2^v.shift)
  ⟨g p.skip,g p.old,g p.extra⟩

def factor (v : Move) : ℚ := (v.weight : ℚ) / 2^v.shift

theorem up_get (v : Move) (p : Prices) (c : Check) :
    factor v * (p.get c : ℚ) ≤ ((up v p).get c : ℚ) := by
  have e := ceilDiv_bound (v.weight*p.get c) (d:=2^v.shift) (by positivity)
  rw [factor,div_mul_eq_mul_div]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at e
  cases c <;> exact e

theorem linear_up (r : Row) (t : ℕ) (s : State) (v : Move) (p : Prices)
    (f : State → ℚ) (nn : ∀ x, 0 ≤ f x) :
    factor v * linear r t s p f ≤ linear r t s (up v p) f := by
  rw [linear,linear,binomial,binomial,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold perCount
  split
  · simp
  rw [mul_list_sum,List.map_map]
  apply List.sum_le_sum
  intro u _
  dsimp only [Function.comp_def,perMove]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (up_get v p u.check)
    (mul_nonneg (by positivity) (nn _))

#print axioms linear_zero
#print axioms linear_collect
#print axioms up_get
#print axioms linear_up
end ClosePool.Early
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
