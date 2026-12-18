import Alias29Clip
namespace Short2755.Primary.RootGame.Alias29
open Finset
noncomputable section
set_option maxHeartbeats 2400000
/-- Interpolation probabilities. Multiplication by 2^(-i) gives the mass in a bin. -/
def tent (x : ℚ) (i : ℕ) :=
  let y := x*2^i
  if i = 0 then max 0 (2*y-1) else max 0 (min (2*y-1) (2-y))

theorem tentNN (x : ℚ) (i : ℕ) : 0 ≤ tent x i := by
  simp only [tent]
  split <;> exact le_max_left .. 

theorem advanceTent (x : ℚ) (hx : x ≤ 1/2) (i : ℕ) :
    tent x (i+1) = tent (2*x) i := by
  have p : x*2^(i+1) = 2*x*2^i := by ring
  simp only [tent,p,Nat.succ_ne_zero,if_false]
  split
  · subst i
    rw [min_eq_left (by norm_num; linarith)]
  · rfl

theorem highTent (n : ℕ) (x : ℚ) (hx : 1/2 ≤ x) (hu : x ≤ 1) (v : ℕ → ℚ) :
    (∑ i ∈ range (n+2), tent x i * v i) = (2*x-1)*v 0 + (2-2*x)*v 1 := by
  have z (j : ℕ) : tent x (j+2) = 0 := by
    have g : (4:ℚ) ≤ 2^(j+2) := by
      exact le_trans (by norm_num : (4:ℚ) ≤ 2^2) (pow_le_pow_right₀ (by norm_num) (by omega))
    have hh : 2-x*2^(j+2) ≤ 0 := by nlinarith
    simp only [tent,Nat.succ_ne_zero,if_false]
    exact max_eq_left (le_trans (min_le_right ..) hh)
  have a : tent x 0 = 2*x-1 := by simp [tent,max_eq_right (by linarith : 0 ≤ 2*x-1)]
  have b : tent x 1 = 2-2*x := by
    norm_num [tent]
    rw [min_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  rw [sum_range_succ',sum_range_succ',a,b]
  simp only [z,zero_mul,sum_const_zero,zero_add]
  ring

theorem tentLaw (n : ℕ) (x : ℚ) (hl : 1 ≤ x*2^n) (hu : x ≤ 1) :
    (∑ i ∈ range (n+1), tent x i) = 1 ∧
    (∑ i ∈ range (n+1), tent x i / 2^i) = x := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero,mul_one] at hl
    rw [le_antisymm hu hl]
    norm_num [tent]
  | succ n ih =>
    by_cases h : 1/2 ≤ x
    · constructor
      · simpa using (highTent n x h hu (fun _ => 1)).trans (by ring : (2*x-1)*1+(2-2*x)*1=1)
      · simp only [div_eq_mul_inv]
        rw [highTent n x h hu]
        ring
    have g := le_of_not_ge h
    obtain ⟨a,b⟩ := ih (2*x) (by convert hl using 1; ring) (by linarith)
    have z : tent x 0 = 0 := by simp [tent,max_eq_left (by linarith : 2*x-1 ≤ 0)]
    rw [sum_range_succ',sum_range_succ' (fun i => tent x i / 2^i),z,zero_div,add_zero,add_zero]
    simp_rw [advanceTent x g]
    refine ⟨a,?_⟩
    simp_rw [pow_succ,div_mul_eq_div_div]
    rw [← sum_div,b]
    ring

theorem tentQuote (n : ℕ) (m d y x : ℚ) (hm : 0 ≤ m) (hd : 0 ≤ d) (hy : 0 ≤ y)
    (hl : 1 ≤ x*2^n) (hu : x ≤ 1) :
    quote m d (y*x) ≤ ∑ i ∈ range (n+1), tent x i * quote m d (y/2^i) := by
  induction n generalizing y x with
  | zero =>
    simp only [pow_zero,mul_one] at hl
    rw [le_antisymm hu hl]
    norm_num [tent]
  | succ n ih =>
    by_cases h : 1/2 ≤ x
    · rw [highTent n x h hu,pow_zero,pow_one,div_one]
      exact quoteGrid hm hd hy (by positivity) (by linarith) (by linarith) (by ring) (by ring)
    have g := le_of_not_ge h
    have a := ih (y/2) (2*x) (by positivity) (by convert hl using 1; ring) (by linarith)
    have z : tent x 0 = 0 := by simp [tent,max_eq_left (by linarith : 2*x-1 ≤ 0)]
    rw [sum_range_succ',z,zero_mul,add_zero]
    rw [show y*x = y/2*(2*x) by ring]
    simp_rw [advanceTent x g, pow_succ', div_mul_eq_div_div]
    exact a
#print axioms tentLaw
#print axioms tentQuote
end
end Short2755.Primary.RootGame.Alias29
