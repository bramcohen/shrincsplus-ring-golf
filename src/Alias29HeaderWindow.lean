import Alias29HeaderLoad
namespace Alias29.Header.Price
open Short2755 Short2755.Primary.RootGame.CountCert
open Short2755.Primary Short2755.Windows Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.Load Short2755.Primary.RootGame.Distinct
open Finset
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
section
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

def debit (k : Fin 3) (j : ℕ) : ℚ := if j ≤ 98 then raw k j else 1

theorem nonnegD (k : Fin 3) (j : ℕ) : 0 ≤ debit k j := by
  unfold debit;split
  · exact rawNN _ _
  · exact zero_le_one
theorem smallD (k : Fin 3) (j : ℕ) (hj : j < 16) : debit k j = 0 := by
  have z : ticket j k = 0 := low ⟨j,hj⟩ k
  simp [debit,show j ≤ 98 by omega,raw,z]

def total (V : ℚ) (n : ℕ) :=
  ∑ k : Fin 3, mult k * single (Reweighted.rate V k) (debit k) n 0

def horizon : ℕ := 1171273575673
def accepted : ℚ := (accTop:ℚ)/2^256

theorem total_le {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z) :
    factor0 * total V horizon ≤ 146000 := by
  have h0 : tightO ∈ tightTable := by simp [tightTable]
  exact aggregate tightO h0 hl hu debit
    (fun _ _ h => (if_neg (not_le.mpr h)).le) (fun _ _ h => (if_pos h).le)

theorem total_nn {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z) (n : ℕ) :
    0 ≤ total V n := by
  apply sum_nonneg
  intro k _
  apply mul_nonneg (show 0 ≤ mult k by unfold mult;positivity)
  have zero (n i : ℕ) : single (Reweighted.rate V k) (fun _ => 0) n i = 0 := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => rw [single,ih,ih];ring
  exact (zero n 0).symm.le.trans (singleMono _ (Reweighted.control hl hu k).1 (nonnegD k) n 0)

theorem total_early {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z) (n : ℕ) (hn : n ≤ horizon) :
    (horizon:ℚ) * total V n ≤ (n:ℚ) * total V horizon := by
  unfold total
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro k _
  rw [mul_left_comm,mul_left_comm (n:ℚ)]
  have h1 : Reweighted.rate V k ≤ Reweighted.rate Zm k :=
    div_le_div_of_nonneg_left (Reweighted.slotPos k) (by decide +kernel) hl
  have h2 : (horizon:ℚ) * Reweighted.rate Zm k ≤ 14 := by fin_cases k <;> decide +kernel
  exact mul_le_mul_of_nonneg_left (early _ (Reweighted.control hl hu k).1 n horizon
    ((mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans h2) hn _ (nonnegD k) (smallD k))
    (by unfold mult;positivity)

def Cases (q a n : ℕ) := n ≤ horizon ∧ ((a ≤ 1024 ∧ n ≤ 8*q) ∨ (a ≤ 71761947897 ∧ 2^80 ≤ q))

theorem comparison {q a n : ℕ} (hw : Cases q a n) :
    500*(a:ℚ)*n ≤ q*accepted*horizon := by
  rcases hw with ⟨hn,⟨ha,hq⟩|⟨ha,hq⟩⟩
  · have u : (a:ℚ) ≤ 1024 := by exact_mod_cast ha
    have v : (n:ℚ) ≤ 8*q := by exact_mod_cast hq
    have b : (500:ℚ)*1024*8 ≤ accepted*horizon := by decide +kernel
    refine (mul_le_mul (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℚ) ≤ 500)) v
      (by positivity) (by norm_num)).trans ?_
    linear_combination (q:ℚ)*b
  · have u : (a:ℚ) ≤ 71761947897 := by exact_mod_cast ha
    have v : (2:ℚ)^80 ≤ q := by exact_mod_cast hq
    have b : (500:ℚ)*71761947897 ≤ 2^80*accepted := by decide +kernel
    exact mul_le_mul (((mul_le_mul_of_nonneg_left u (by norm_num : (0:ℚ) ≤ 500)).trans b).trans
      (mul_le_mul_of_nonneg_right v (by decide +kernel : 0 ≤ accepted)))
      (Nat.cast_le.mpr hn) (by positivity) (mul_nonneg (by positivity) (by decide +kernel))

theorem omitted {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z) {q a n : ℕ} (hw : Cases q a n) :
    2*(a:ℚ)*total V n ≤ q*accepted*total V horizon/250 := by
  have c := comparison hw
  have h := total_early hl hu n hw.1
  have r := total_nn hl hu horizon
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < horizon by decide +kernel)
  linear_combination 2*(a:ℚ)*h + total V horizon/250*c
#print axioms omitted
end
end Alias29.Header.Price
