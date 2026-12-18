import Alias29Weights
namespace Short2755.Primary.RootGame.Alias29.Load
open Windows CountCert Second Distinct Finset
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 100000
def endPt (w : Row) (y k j : ℕ) :=
  cdv ((n w*tickets k)^j*e w k y) (j.factorial * denom y^j)
def upper (w : Row) (k j : ℕ) := max (endPt w 0 k j) (endPt w 1 k j)
def bound (w : Row) (k j : ℕ) := (upper w k j : ℚ)/2^160
variable {w : Row} (cert : valid w)
include cert
theorem exponential {k y : Nat} (hk : k < 3) (hy : y < 2) (hY : 0 < denom y) :
    Real.exp (-(((n w - 128 : Nat) : ℝ) * ((tickets k : ℝ) / denom y))) ≤ (e w k y : ℝ) / 2 ^ 160 := by
  obtain ⟨h1, h2⟩ := (cert k hk).2 y hy
  revert h1 h2
  generalize x w k y = x1
  generalize e w k y = x2
  generalize tickets k = s
  generalize denom y = Y at *
  generalize n w - 128 = m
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
theorem endpoint {k y j : Nat} (hk : k < 3) (hy : y < 2) (hY : 0 < denom y) :
    (n w : ℝ) ^ j / (j.factorial : ℝ) * (((tickets k : ℝ) / denom y) ^ j *
      Real.exp (-(((n w - 128 : Nat) : ℝ) * ((tickets k : ℝ) / denom y)))) ≤ (endPt w y k j : ℝ) / 2 ^ 160 := by
  have h := exponential cert hk hy hY
  have hc := cdv_le (a := (n w * tickets k) ^ j * e w k y) (b := Nat.factorial j * denom y ^ j )
    (by positivity)
  unfold endPt
  generalize cdv ((n w * tickets k) ^ j * e w k y) (Nat.factorial j * denom y ^ j ) = R at *
  generalize Real.exp _ = E at *
  generalize e w k y = x at *
  generalize tickets k = s at *
  generalize n w = n at *
  generalize denom y = Y at *
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hf : (0 : ℝ) < j.factorial := by positivity
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ hc
  push_cast
  calc (n : ℝ) ^ j / j.factorial * ((s / Y) ^ j * E) * 2 ^ 160 ≤ (n : ℝ) ^ j / j.factorial * ((s / Y) ^ j * (x / 2 ^ 160)) * 2 ^ 160 := by gcongr
    _ = _ := by rw [div_pow, mul_pow]; field_simp

omit cert
theorem ends (Z Zm n s a b j : ℕ) (hj : j ≤ 128) (hn : 128 ≤ n)
    (hz : 0 < Z) (hy : 0 < Zm) (sf : 0 < s ∧ s ≤ Zm)
    (h : (n-128)*s ≤ ((n-128)*s/Z+1)*Zm)
    (h0 : (n:ℝ)^j / j.factorial * (((s:ℝ)/Z)^j *
      Real.exp (-(((n-128:ℕ):ℝ)*((s:ℝ)/Z)))) ≤ (a:ℝ)/2^160)
    (h1 : (n:ℝ)^j / j.factorial * (((s:ℝ)/Zm)^j *
      Real.exp (-(((n-128:ℕ):ℝ)*((s:ℝ)/Zm)))) ≤ (b:ℝ)/2^160)
    {V : ℝ} (hl : Zm ≤ V) (hu : V ≤ Z) :
    (n.choose j : ℝ) * ((s:ℝ)/V)^j * (1 - (s:ℝ)/V)^(n-j)
       ≤ ((max a b : ℕ) : ℝ)/2^160 := by
  have hv : (0:ℝ) < V := lt_of_lt_of_le (by exact_mod_cast hy) hl
  have hr : (s:ℝ)/V ≤ 1 :=
    (div_le_one hv).mpr ((show (s:ℝ) ≤ Zm by exact_mod_cast sf.2).trans hl)
  have x := interval (j:=j) hz hy sf.1 h hl hu
  refine (binom_le (by positivity) hr hj hn).trans
    ((mul_le_mul_of_nonneg_left x (by positivity)).trans ?_)
  rw [mul_max_of_nonneg _ _ (by positivity),Nat.cast_max,←max_div_div_right (by positivity)]
  exact max_le_max h0 h1


theorem phys (r : Row) (hr : r ∈ tightTable) (k : Fin 3) (j : ℕ) (hj : j ≤ 128)
    {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z) :
    prob (2^40+r.cap) (Reweighted.rate V k) j ≤ bound r k j := by
  have sf : 0 < tickets k ∧ tickets k ≤ denom 1 := by fin_cases k <;> decide +kernel
  have hn : 128 ≤ n r := le_trans (by decide : 128 ≤ 2^40) (Nat.le_add_right _ _)
  have good := checked r hr
  have p0 := endpoint (j:=j) good k.isLt (by decide : 0 < 2) (by decide +kernel)
  have p1 := endpoint (j:=j) good k.isLt (by decide : 1 < 2) (by decide +kernel)
  have lo : (denom 1:ℝ) ≤ 29*(V:ℝ) := by
    change ((29 * Zm : ℕ):ℝ) ≤ _
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by positivity)
  have hi : 29*(V:ℝ) ≤ (denom 0:ℝ) := by
    change _ ≤ ((29 * Z : ℕ):ℝ)
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (by positivity)
  have eq : Reweighted.rate V k = (tickets k:ℚ)/(29*V) := by
    rw [Reweighted.rate,div_mul_eq_div_div]
    congr 1
    fin_cases k <;> decide +kernel
  rw [eq]
  unfold prob bound upper
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  have z := ends _ _ (n r) _ _ _ j hj hn
    (by decide +kernel : 0 < denom 0) (by decide +kernel : 0 < denom 1) sf (good k k.isLt).1
    p0 p1 lo hi
  rw [Nat.cast_max] at z
  exact z
theorem singlePrice (r : Row) (hr : r ∈ tightTable) (k : Fin 3)
    {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z)
    (f : ℕ → ℚ) (hf : Good f) (h0 : f 0 = 0) :
    single (Reweighted.rate V k) f (2^40+r.cap) 0 ≤
      ∑ i ∈ range 28, bound r k (i+1) * f (i+1) := by
  rw [exactSingle _ _ hf, sum_range_succ']
  simp only [Nat.zero_add, h0, mul_zero, add_zero]
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right (phys r hr k _ (by have := mem_range.mp hi; omega)
    hl hu) (hf.nn _)


#print axioms phys
#print axioms singlePrice
end
end Short2755.Primary.RootGame.Alias29.Load
