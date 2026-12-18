import Alias29Tents
namespace Short2755.Primary.RootGame.Alias29
open Finset
noncomputable section
set_option maxHeartbeats 3800000
def bin (r f i : ℕ) : ℕ :=
  if i=0 then 2*f*2048 - r*2048
  else min (2*f*2048 - r*2048/2^i) (r*4096/2^i - f*2048)

theorem roundPower (r i : ℕ) (hi : i ≤ 11) :
    (↑(r*2048/2^i : ℕ):ℚ) = (r:ℚ)*2048/2^i ∧
    (↑(r*4096/2^i : ℕ):ℚ) = (r:ℚ)*4096/2^i := by
  have a : 2^i ∣ r*2048 := dvd_mul_of_dvd_right (pow_dvd_pow 2 hi) r
  have b : 2^i ∣ r*4096 := dvd_mul_of_dvd_right (pow_dvd_pow 2 (le_trans hi (by decide : 11 ≤ 12))) r
  rw [Nat.cast_div a (by positivity),Nat.cast_div b (by positivity)]
  push_cast
  exact ⟨rfl,rfl⟩

theorem natSub (a b : ℕ) : (↑(a-b : ℕ):ℚ) = max 0 ((a:ℚ)-b) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero,
      max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr (by omega)))]

theorem binEq (r f i : ℕ) (hr : 0 < r) (hi : i ≤ 11) :
    (bin r f i:ℚ)/(r*2048) = tent ((f:ℚ)/r) i / 2^i := by
  have hr' : (0:ℚ) < r := by exact_mod_cast hr
  have hp : (0:ℚ) < 2^i := by positivity
  by_cases e : i=0
  · subst i
    simp only [bin,if_true,tent,pow_zero,mul_one,div_one,natSub]
    rw [← max_div_div_right (by positivity : (0:ℚ) ≤ r*2048),zero_div]
    congr 1
    push_cast
    field_simp
  rw [bin, if_neg e,Nat.cast_min,natSub,natSub, (roundPower _ _ hi).1, (roundPower _ _ hi).2]
  simp only [tent,if_neg e]
  rw [← min_div_div_right (by positivity : (0:ℚ) ≤ r*2048),← max_div_div_right (by positivity : (0:ℚ) ≤ r*2048),
    ← max_div_div_right (by positivity : (0:ℚ) ≤ r*2048),← max_div_div_right hp.le,← min_div_div_right hp.le,
    zero_div,zero_div,← max_min_distrib_left]
  congr 2 <;> push_cast <;> field_simp <;> ring

theorem binQuote (r f : ℕ) (hr : 0 < r) (cap : r ≤ 2048) (hf : f ≤ r)
    (m d y : ℚ) (hm : 0 ≤ m) (hd : 0 ≤ d) (hy : 0 ≤ y) :
    quote m d (y*((f:ℚ)/r)) ≤ ∑ i ∈ range 12,
      (bin r f i:ℚ)/(r*2048) * quote m (1/2^i*d) y := by
  by_cases h : f = 0
  · subst f
    have z (i : ℕ) : bin r 0 i = 0 := by simp [bin]
    simp [z,quote,keep,hm]
  have hr' : (0:ℚ) < r := by exact_mod_cast hr
  have hlo : 1 ≤ ((f:ℚ)/r)*2^11 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr',one_mul]
    have : r ≤ f*2^11 := by norm_num; omega
    exact_mod_cast this
  refine (tentQuote 11 m d y _ hm hd hy hlo ((div_le_one hr').mpr (Nat.cast_le.mpr hf))).trans_eq ?_
  apply sum_congr rfl
  intro i hi
  rw [binEq _ _ _ hr (Nat.le_of_lt_succ (mem_range.mp hi)),
    show y/2^i = 1/2^i*y by ring,quoteScale hm hd hy (by positivity)]
  ring
#print axioms binQuote
end
end Short2755.Primary.RootGame.Alias29
