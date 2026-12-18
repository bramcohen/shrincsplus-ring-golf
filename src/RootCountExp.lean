import RootDistinctTape
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Bounds
namespace Short2755.Primary.RootGame.CountCert
open Windows Second
open _root_.Short2755.Primary.Grid.Join.Measure
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000
noncomputable section
-- Adapted from the local reference S2795.CenLoad and Match.CodeWCovLoad.
def expsum (X : Nat) : Nat := (List.range 90).foldl (fun s k => s + X^k * (Nat.factorial 89 / Nat.factorial k) * 2^(80*(89-k))) 0
/-- `p^j e^(-mp)` is largest at an end of `[a, b]` if its peak `j/m` is not inside. -/
theorem peak {m a b p : ℝ} (j : Nat) (hm : 0 ≤ m) (ha : 0 < a) (h1 : a ≤ p) (h2 : p ≤ b) (h : (j : ℝ) ≤ m * a ∨ m * b ≤ j) :
    p ^ j * Real.exp (-(m * p)) ≤ max (a ^ j * Real.exp (-(m * a))) (b ^ j * Real.exp (-(m * b))) := by
  have key : ∀ c : ℝ, 0 < c → (j : ℝ) * (p / c - 1) ≤ m * (p - c) → p ^ j * Real.exp (-(m * p)) ≤ c ^ j * Real.exp (-(m * c)) := by
    intro c hc hle
    have h3 : (p / c) ^ j ≤ Real.exp (m * (p - c)) := by
      calc (p / c) ^ j ≤ Real.exp (p / c - 1) ^ j :=
            pow_le_pow_left₀ (div_nonneg (ha.le.trans h1) hc.le) (by linarith [Real.add_one_le_exp (p / c - 1)]) _
        _ = Real.exp (j * (p / c - 1)) := by rw [← Real.exp_nat_mul]
        _ ≤ _ := Real.exp_le_exp.mpr hle
    have e : p ^ j = c ^ j * (p / c) ^ j := by rw [← mul_pow, mul_div_cancel₀ _ hc.ne']
    calc p ^ j * Real.exp (-(m * p)) ≤ c ^ j * Real.exp (m * (p - c)) * Real.exp (-(m * p)) := by rw [e]; gcongr
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rcases h with h | h
  · refine (key a ha ?_).trans (le_max_left _ _)
    have : (j : ℝ) * (p / a - 1) = j * ((p - a) / a) := by field_simp
    rw [this]
    calc (j : ℝ) * ((p - a) / a) ≤ m * a * ((p - a) / a) := mul_le_mul_of_nonneg_right h (div_nonneg (by linarith) ha.le)
      _ = _ := by field_simp
  · have hb : 0 < b := ha.trans_le (h1.trans h2)
    refine (key b hb ?_).trans (le_max_right _ _)
    have : (j : ℝ) * (p / b - 1) = -(j * ((b - p) / b)) := by field_simp; ring
    rw [this]
    have h4 : m * b * ((b - p) / b) ≤ j * ((b - p) / b) := mul_le_mul_of_nonneg_right h (div_nonneg (by linarith) hb.le)
    have h5 : m * b * ((b - p) / b) = m * (b - p) := by field_simp
    linarith

/-- Binomial mass by the Poisson form. -/
theorem binom_le {n j d : Nat} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hj : j ≤ d) (hd : d ≤ n) :
    (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) ≤ (n : ℝ) ^ j / (j.factorial : ℝ) * (p ^ j * Real.exp (-(((n - d : Nat) : ℝ) * p))) := by
  have a : (n.choose j : ℝ) ≤ (n : ℝ) ^ j / (j.factorial : ℝ) := Nat.choose_le_pow_div j n
  have b : (1 - p) ^ (n - j) ≤ Real.exp (-(((n - d : Nat) : ℝ) * p)) := by
    calc (1 - p) ^ (n - j) ≤ (1 - p) ^ (n - d) := pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
      _ ≤ Real.exp (-p) ^ (n - d) := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [mul_assoc]
  exact mul_le_mul a (mul_le_mul_of_nonneg_left b (by positivity)) (by have : 0 ≤ 1 - p := by linarith
                                                                       positivity) (by positivity)

theorem cdv_le {a b : Nat} (hb : 0 < b) : (a : ℝ) / b ≤ cdv a b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have : a ≤ cdv a b * b := by
    unfold cdv
    have h := Nat.lt_div_mul_add (a := a + b - 1) hb
    omega
  exact_mod_cast this

theorem expsum_le (X : Nat) : (expsum X : ℝ) ≤ (Nat.factorial 89 * 2 ^ (80 * 89) : Nat) * Real.exp ((X : ℝ) / 2 ^ 80) := by
  have hg : ∀ (g : Nat → Nat) (n : Nat), (List.range n).foldl (fun s k => s + g k) 0 = ∑ k ∈ Finset.range n, g k := fun g n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; rfl
  unfold expsum
  rw [hg]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (X : ℝ) / 2 ^ 80 by positivity) 90
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity))
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ 89 := by have := Finset.mem_range.mp hk; omega
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_div (Nat.factorial_dvd_factorial hk) hf]
  have e : ((2 ^ (80 * 89) : Nat) : ℝ) = (2 ^ 80) ^ k * ((2 ^ (80 * (89 - k)) : Nat) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul, Nat.cast_ofNat, ← pow_add]; congr 1; omega
  rw [Nat.cast_mul, e, Nat.cast_pow]
  generalize ((2 ^ (80 * (89 - k)) : Nat) : ℝ) = B
  generalize (Nat.factorial 89 : ℝ) = F
  have : ((2 : ℝ) ^ 80) ≠ 0 := by positivity
  generalize (2 : ℝ) ^ 80 = T at *
  rw [div_pow]; field_simp


def Cert [Data] := ∀ k < 3,
  (Second.LD-128)*slot k ≤ ((Second.LD-128)*slot k/Z + 1) * Zm ∧
  ∀ y < 2, ex1 k y * Y y ≤ (Second.LD-128)*slot k*2^80 ∧
    2^160 * (Nat.factorial 89 * 2^(80*89)) ≤ ex2 k y * expsum (ex1 k y)

variable [d : Data] (cert : @Cert d)
include cert
/-- `ex` bounds the exponential. -/
theorem ex_le {k y : Nat} (hk : k < 3) (hy : y < 2) (hY : 0 < Y y) :
    Real.exp (-(((Second.LD - 128 : Nat) : ℝ) * ((slot k : ℝ) / Y y))) ≤ (ex2 k y : ℝ) / 2 ^ 160 := by
  obtain ⟨h1, h2⟩ := (cert k hk).2 y hy
  revert h1 h2
  generalize ex1 k y = x1
  generalize ex2 k y = x2
  generalize slot k = s
  generalize Y y = Y at *
  generalize Second.LD - 128 = m
  intro h1 h2
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have a : (x1 : ℝ) / 2 ^ 80 ≤ (m : ℝ) * ((s : ℝ) / Y) := by
    have : (x1 : ℝ) * Y ≤ m * s * 2 ^ 80 := by exact_mod_cast h1
    rw [div_le_iff₀ (by positivity), ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hY']; exact this
  have b : (2 : ℝ) ^ 160 * (Nat.factorial 89 * 2 ^ (80 * 89) : Nat) ≤ x2 * expsum x1 := by
    have := (Nat.cast_le (α := ℝ)).mpr h2
    rwa [Nat.cast_mul, Nat.cast_mul x2, Nat.cast_pow, Nat.cast_ofNat] at this
  have c := expsum_le x1
  have hF : (0 : ℝ) < (Nat.factorial 89 * 2 ^ (80 * 89) : Nat) := by
    rw [Nat.cast_pos]; exact Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (by decide))
  generalize ((Nat.factorial 89 * 2 ^ (80 * 89) : Nat) : ℝ) = F at *
  have d : (2 : ℝ) ^ 160 ≤ x2 * Real.exp ((x1 : ℝ) / 2 ^ 80) := by
    have := b.trans (mul_le_mul_of_nonneg_left c (Nat.cast_nonneg x2))
    rw [mul_left_comm, mul_comm F] at this
    exact le_of_mul_le_mul_right this hF
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by
    have : (0 : ℝ) < x2 := by
      rcases Nat.eq_zero_or_pos x2 with h | h
      · rw [h] at d; norm_num at d
      · exact_mod_cast h
    positivity), inv_div]
  rw [div_le_iff₀ (by
      rcases Nat.eq_zero_or_pos x2 with h | h
      · rw [h] at d; norm_num at d
      · exact_mod_cast h), mul_comm]
  exact d.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr a) (Nat.cast_nonneg _))

/-- One end of the interval, in the units of `pe`. -/
theorem pe_le {k y j : Nat} (hk : k < 3) (hy : y < 2) (hY : 0 < Y y) :
    (Second.LD : ℝ) ^ j / (j.factorial : ℝ) * (((slot k : ℝ) / Y y) ^ j *
      Real.exp (-(((Second.LD - 128 : Nat) : ℝ) * ((slot k : ℝ) / Y y)))) ≤ (pe y k j : ℝ) / 2 ^ 120 := by
  have h := ex_le cert hk hy hY
  have hc := cdv_le (a := (Second.LD * slot k) ^ j * ex2 k y) (b := Nat.factorial j * Y y ^ j * 2 ^ 40)
    (by positivity)
  unfold pe
  generalize cdv ((Second.LD * slot k) ^ j * ex2 k y) (Nat.factorial j * Y y ^ j * 2 ^ 40) = R at *
  generalize Real.exp _ = E at *
  generalize ex2 k y = x at *
  generalize slot k = s at *
  generalize Second.LD = n at *
  generalize Y y = Y at *
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hf : (0 : ℝ) < j.factorial := by positivity
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ hc
  push_cast
  calc (n : ℝ) ^ j / j.factorial * ((s / Y) ^ j * E) * 2 ^ 120 ≤ (n : ℝ) ^ j / j.factorial * ((s / Y) ^ j * (x / 2 ^ 160)) * 2 ^ 120 := by gcongr
    _ = _ := by rw [div_pow, mul_pow]; field_simp; ring

#print axioms pe_le
end
end Short2755.Primary.RootGame.CountCert
