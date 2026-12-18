import Uniform2754RimArithmeticScaleReducedCap
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive
open Finset
set_option maxHeartbeats 1500000
abbrev Seq := ℕ → ℤ

/-- The binary operation on exponential generating series in integral coordinates. -/
def conv (a b : Seq) (n : ℕ) : ℤ :=
  ((List.range (n+1)).map fun i => (n.choose i : ℤ) * a i * b (n-i)).sum

def powers (x : ℤ) : Seq := fun i => x^i

theorem list_finite (n : ℕ) (f : Seq) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,sum_range_succ,ih]

theorem conv_comm (a b : Seq) : conv a b = conv b a := by
  funext n
  simp only [conv,list_finite]
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ n := by simpa using mem_range.mp hi
  rw [Nat.add_sub_cancel,Nat.choose_symm h,Nat.sub_sub_self h]
  ring

private theorem bounds (f : Seq) (n m : ℕ) (e : n ≤ m) :
    (∑ i ∈ range (n+1), (n.choose i : ℤ) * f i) =
    ∑ i ∈ range (m+1), (n.choose i : ℤ) * f i := by
  apply sum_subset (range_mono (by omega))
  intro i _ hi
  simp only [mem_range] at hi
  rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]

private theorem symmetric (n i j : ℕ) :
    (n.choose i : ℤ) * ((n-i).choose j : ℤ) =
    (n.choose j : ℤ) * ((n-j).choose i : ℤ) := by
  rw [←Nat.cast_mul,←Nat.cast_mul]
  have x := Nat.choose_mul (n:=n) (k:=i+j) (s:=i) (by omega)
  have y := Nat.choose_mul (n:=n) (k:=i+j) (s:=j) (by omega)
  rw [show i+j-i=j by omega] at x
  rw [show i+j-j=i by omega,Nat.choose_symm_of_eq_add (a:=j) (b:=i) (by omega)] at y
  rw [←x,←y]

/-- Move a scalar sequence through an arbitrary family indexed by the
outer selection count. The family may have a different support at each count. -/
theorem exchange (a : Seq) (b : ℕ → Seq) (n : ℕ) :
    ((List.range (n+1)).map fun i => (n.choose i : ℤ) * conv a (b i) (n-i)).sum =
    conv a (fun k => ((List.range (k+1)).map fun i => (k.choose i : ℤ) * b i (k-i)).sum) n := by
  simp only [conv,list_finite]
  have x (i : ℕ) := bounds (fun j => a j * b i (n-i-j)) (n-i) n (by omega)
  have y (j : ℕ) := bounds (fun i => b i (n-j-i)) (n-j) n (by omega)
  simp only [mul_assoc,x,y,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [show n-j-i = n-i-j by omega]
  rw [←mul_assoc,symmetric]
  ring

theorem conv_swap (a b d : Seq) : conv b (conv a d) = conv a (conv b d) := by
  funext n
  have eq (i k : ℕ) : b i * conv a d k = conv a (fun r => b i * d r) k := by
    simp only [conv,list_finite,mul_sum]
    apply sum_congr rfl
    intros
    ring
  simpa only [conv,mul_assoc] using
    (show ((List.range (n+1)).map fun i => (n.choose i : ℤ) * (b i * conv a d (n-i))).sum =
      conv a (fun k => ((List.range (k+1)).map fun i => (k.choose i : ℤ) * (b i * d (k-i))).sum) n by
        simp only [eq]
        exact exchange a (fun i r => b i * d r) n)

theorem conv_assoc (a b d : Seq) : conv (conv a b) d = conv a (conv b d) := by
  rw [conv_comm _ d,conv_swap,conv_comm d]

theorem conv_powers (x y : ℤ) : conv (powers x) (powers y) = powers (x+y) := by
  funext n
  rw [conv,list_finite,powers,add_pow]
  apply sum_congr rfl
  intros
  unfold powers
  ring

#print axioms exchange
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive
