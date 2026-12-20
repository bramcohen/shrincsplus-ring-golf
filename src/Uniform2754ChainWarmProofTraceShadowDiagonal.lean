import Uniform2754ChainWarmProofTraceShadowAge
import Mathlib.Algebra.BigOperators.Intervals

namespace WarmCore.Intake.Shadow.AgeTerm
open Finset

/-- Factor the price of the j fresh arrivals at overlap l. The first
factor absorbs the overlap and the second is independent of the source. -/
theorem split_price {j l : ℕ} (hl : l ≤ j) (ρ : ℚ) :
    (j.choose l : ℚ) * l.factorial * (ρ^j / j.factorial) =
      ρ^l * (ρ^(j-l) / (j-l).factorial) := by
  have hj : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hv : ((j-l).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hfac : (j.choose l : ℚ) * l.factorial * (j-l).factorial = j.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hl
  rw [show ρ^j = ρ^l * ρ^(j-l) by rw [← pow_add, Nat.add_sub_of_le hl]]
  field_simp
  linear_combination ρ^l * ρ^(j-l) * hfac

/-- One coefficient of the product of the age polynomial and (1+ρX)^d,
with the old tagged and untagged choices fixed by z. -/
def headCoeff (z : AgeTerm) (ρ : ℚ) (d l : ℕ) :=
  (z.flags : ℚ) * d.choose l * ρ^l

def diagonal (ρ : ℚ) (v : ℕ) := ρ^v / v.factorial

private theorem range_switch (d j : ℕ) (f : ℕ → ℚ)
    (h : ∀ l, d < l ∨ j < l → f l = 0) :
    ∑ l ∈ range (d+1), f l = ∑ l ∈ range (j+1), f l := by
  rcases le_total d j with hd|hj
  · apply sum_subset (range_mono (Nat.succ_le_succ hd))
    intro l _ hl
    exact h l (Or.inl (by simp only [mem_range] at hl; omega))
  · symm
    apply sum_subset (range_mono (Nat.succ_le_succ hj))
    intro l _ hl
    exact h l (Or.inr (by simp only [mem_range] at hl; omega))

/-- Let D=c+d be the relative source degree and m=h+t+j the requested
arrival count. At output offset u only terms with D+v=m+u survive.
The diagonal factor is shared by every age and flag in the same plane. -/
theorem push_diagonal (z : AgeTerm) {ρ w : ℚ} (hρ : 1 ≤ ρ) (hw : 0 ≤ w)
    (N : ℕ) (K : ℕ → ℚ) (u : ℕ) :
    pushK N (z.edge hρ hw) K u =
      ∑ v ∈ range (z.j+1),
        (∑ d ∈ range (N+1),
          if z.c+d+v = z.h+z.t+z.j+u then K d * z.headCoeff ρ d (z.j-v) else 0)
          * diagonal ρ v * w := by
  simp only [pushK, edge, sum_mul]
  rw [sum_comm (s := range (z.j+1))]
  apply sum_congr rfl
  intro d _
  rw [range_switch d z.j _ (by
    intro l h
    rcases h with hd|hj
    · simp [Nat.choose_eq_zero_of_lt hd]
    · simp [Nat.choose_eq_zero_of_lt hj])]
  rw [← sum_range_reflect (fun v =>
    (if z.c+d+v = z.h+z.t+z.j+u then K d * z.headCoeff ρ d (z.j-v) else 0)
      * diagonal ρ v * w) (z.j+1)]
  apply sum_congr rfl
  intro l hl
  have hj : l ≤ z.j := by simpa using hl
  by_cases hd : l ≤ d
  · have he : (u = z.c - (z.h + z.t) + d - l) ↔
        z.c+d+(z.j-l) = z.h+z.t+z.j+u := by have := z.valid; omega
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hj, he, headCoeff, diagonal, Nat.cast_mul]
    split
    · linear_combination K d * (d.choose l : ℚ) * (z.flags : ℚ) * w * split_price hj ρ
    · ring
  · simp [headCoeff, Nat.sub_sub_self hj, Nat.choose_eq_zero_of_lt (lt_of_not_ge hd)]

private theorem fact_ratio {v M : ℕ} (h : v ≤ M) :
    (v.factorial : ℚ) * M.descFactorial (M-v) = M.factorial := by
  have hf := Nat.factorial_mul_descFactorial (Nat.sub_le M v)
  rw [Nat.sub_sub_self h] at hf
  exact_mod_cast hf

/-- If the head at D is encoded over a^D, every contribution to U=D+v
shares the denominator a^U M!, where v ≤ M. -/
theorem diagonal_scale {v M : ℕ} (hv : v ≤ M) (D : ℕ) (x a b : ℚ) (ha : a ≠ 0) :
    x / a^D * diagonal (b/a) v =
      x * b^v * M.descFactorial (M-v) / (a^(D+v) * M.factorial) := by
  have hm : (M.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h0 : (v.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [diagonal, div_pow, pow_add]
  field_simp
  linear_combination -x * b^v * fact_ratio hv

/-- Different m and M can be added as integers by lifting to the common
power at d+L and common factorial L!. For the short rows L is nine. -/
theorem route_scale {m M L : ℕ} (hm : m ≤ L) (hM : M ≤ L)
    (d : ℕ) (x a : ℚ) (ha : a ≠ 0) :
    x / (a^(d+m) * M.factorial) =
      x * a^(L-m) * L.descFactorial (L-M) / (a^(d+L) * L.factorial) := by
  have hl : (L.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h0 : (M.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [show a^(d+L) = a^(d+m) * a^(L-m) by rw [← pow_add]; congr 1; omega]
  field_simp
  linear_combination -x * fact_ratio hM

#print axioms push_diagonal
#print axioms diagonal_scale
#print axioms route_scale
end WarmCore.Intake.Shadow.AgeTerm
