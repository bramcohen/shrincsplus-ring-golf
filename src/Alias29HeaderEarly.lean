import Alias29HeaderLoad
namespace Alias29.Header.Price
open Short2755 Short2755.Primary.RootGame.CountCert
open Short2755.Primary Short2755.Windows Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.Load Short2755.Primary.RootGame.Distinct
open Finset
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000

theorem linearNext (p : ℚ) (hp : Safe p) (n j : ℕ) (hj : 16 ≤ j) (h : n*p ≤ 14) :
    (n+1:ℚ)*prob n p j ≤ n*prob (n+1) p j := by
  have a := hp.lo
  have b : 0 ≤ 1-p := by linarith [hp.hi]
  by_cases e : j ≤ n
  · have c := congrArg (Nat.cast (R:=ℚ)) (Nat.choose_mul_succ_eq n j)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at c
    push_cast at c
    have d : (n:ℚ)+1-j ≤ n*(1-p) := by
      have h16 : (16:ℚ) ≤ j := by exact_mod_cast hj
      linarith
    unfold prob
    rw [show n+1-j=n-j+1 by omega,pow_succ]
    refine le_trans (b:=(((n+1).choose j:ℚ)*p^j*(1-p)^(n-j))*((n:ℚ)+1-j)) ?_ ?_
    · linear_combination p^j*(1-p)^(n-j)*c
    · exact (mul_le_mul_of_nonneg_left d (by positivity)).trans_eq (by ring)
  · unfold prob
    rw [Nat.choose_eq_zero_of_lt (by omega : n < j),Nat.cast_zero,zero_mul,zero_mul,mul_zero]
    positivity

theorem linearTo (p : ℚ) (hp : Safe p) (n N j : ℕ) (hj : 16 ≤ j) (h : N*p ≤ 14) (hn : n ≤ N) :
    (N:ℚ)*prob n p j ≤ n*prob N p j := by
  induction N, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    by_cases z : m = 0
    · subst m
      have en : n=0 := by omega
      simp [en,prob,Nat.choose_eq_zero_of_lt (by omega : 0<j)]
    have h1 := (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr (Nat.le_succ m)) hp.lo).trans h
    have h2 := linearNext p hp m j hj h1
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < m by positivity)
    linear_combination ((m:ℚ)+1)*(ih h1) + (n:ℚ)*h2

theorem truncateSingle (p : ℚ) (f : ℕ → ℚ) (N n i : ℕ) (h : i+n ≤ N) :
    single p f n i = single p (fun j => if j ≤ N then f j else 0) n i := by
  induction n generalizing i with
  | zero => simp [single,show i ≤ N by omega]
  | succ n ih => rw [single,single,ih i (by omega),ih (i+1) (by omega)]

theorem early (p : ℚ) (hp : Safe p) (n N : ℕ) (h : N*p ≤ 14) (hn : n ≤ N)
    (f : ℕ → ℚ) (hf : ∀ i, 0 ≤ f i) (hz : ∀ i, i < 16 → f i = 0) :
    (N:ℚ)*single p f n 0 ≤ n*single p f N 0 := by
  let g := fun j => if j ≤ N then f j else 0
  have cut : ∀ i, N < i → g i = 0 := fun _ h => if_neg (by omega)
  rw [truncateSingle p f N n 0 (by omega),truncateSingle p f N N 0 (by omega),
    finiteSingle p g N cut,finiteSingle p g N cut,mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  simp only [Nat.zero_add,g,if_pos (show i ≤ N from Nat.lt_succ_iff.mp (mem_range.mp hi))]
  by_cases l : i < 16
  · rw [hz i l];simp
  rw [←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (linearTo p hp n N i (by omega) h hn) (hf i)
#print axioms early
end
end Alias29.Header.Price

-- rss41003
