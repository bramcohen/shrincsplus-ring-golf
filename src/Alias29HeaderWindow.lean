import Alias29HeaderEarly
namespace Alias29.Header.Price
open Short2755 Short2755.Primary.RootGame.CountCert
open Short2755.Primary Short2755.Windows Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.Load Short2755.Primary.RootGame.Distinct
open Finset
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000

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

-- rss41003
