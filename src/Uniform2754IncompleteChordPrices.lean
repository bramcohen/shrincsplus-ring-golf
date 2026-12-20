import Uniform2754IncompleteChords

namespace Uniform2754.IncompleteRows
open Finset
noncomputable section

/-- Raise the maximal-anchor certificate to the common denominator.
The two bounds can overestimate the true endpoint prices independently. -/
theorem markerPowers {r : ℕ} (hr : 2 ≤ r) {x A B : ℚ≥0}
    (actual : x ^ r ≤ A * B ^ (r-1)) (u : ℕ → ℚ≥0)
    (node : ∀ e, e ∈ [4,6,7,8] → A ^ (8-e) * B ^ e ≤ u e ^ 8) :
    let l := lowerNode r
    let b := upperNode r
    let k := 8*(r-1)-r*l
    let m := r*(b-l)
    x ^ m ≤ u l ^ (m-k) * u b ^ k := by
  let l := lowerNode r
  let b := upperNode r
  let k := 8*(r-1)-r*l
  let m := r*(b-l)
  have hl : l ∈ [4,6,7,8] := by unfold l lowerNode; split_ifs <;> simp
  have hb : b ∈ [4,6,7,8] := by unfold b upperNode; split_ifs <;> simp
  have ex : (8-l)*(m-k)+(8-b)*k = 8*(b-l) ∧ l*(m-k)+b*k = (r-1)*(8*(b-l)) := by
    unfold m k b l lowerNode upperNode
    split_ifs <;> norm_num <;> omega
  apply le_of_pow_le_pow_left₀ (show 8 ≠ 0 by decide) (by positivity)
  have z := mul_le_mul (pow_le_pow_left₀ (by positivity) (node l hl) (m-k))
    (pow_le_pow_left₀ (by positivity) (node b hb) k) (by positivity) (by positivity)
  rw [mul_pow,mul_pow,mul_mul_mul_comm,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    ← pow_add,← pow_add,ex.1,ex.2] at z
  have w := pow_le_pow_left₀ (by positivity) actual (8*(b-l))
  rw [mul_pow,← pow_mul B] at w
  convert w.trans z using 1
  · simp only [← pow_mul, l, b]; ring
  · rw [mul_pow]; simp only [← pow_mul, m, k, l, b]; ring

theorem markerChord {ι : Type*} (s : Finset ι) (R : Roots) {r : ℕ} (hr : 2 ≤ r)
    (x A B : ι → ℚ≥0) (u : ℕ → ι → ℚ≥0) (bill : ℕ → ℚ≥0)
    (actual : ∀ i ∈ s, x i ^ r ≤ A i * B i ^ (r-1))
    (node : ∀ i ∈ s, ∀ e, e ∈ [4,6,7,8] → A i ^ (8-e) * B i ^ e ≤ u e i ^ 8)
    (cost : ∀ e, ∑ i ∈ s, u e i ≤ bill e) :
    ∑ i ∈ s, x i ≤ chord R r bill :=
  suffixChord s R hr x u bill cost fun i hi =>
    markerPowers hr (actual i hi) (fun e => u e i) (node i hi)

/-- The actual terminal marked price supplies the two endpoint powers. -/
theorem priceNode (R : Roots) (a i e : ℕ) (he : e ≤ 8) :
    ((2:ℚ≥0)^(a-i) / 2^(min 2 (a-i)))^(8-e) *
      ((2:ℚ≥0)^(a-i) / 2^(i-a))^e ≤ (price R a e i).2 ^ 8 := by
  unfold price
  dsimp only
  apply le_trans _ (R.sound 8 _ (by decide))
  rw [div_pow,div_pow,div_mul_div_comm,← pow_add,Nat.sub_add_cancel he,
    ← pow_mul,← pow_mul,← pow_mul,← pow_add]
  rw [show min 2 (a-i)*(8-e)+(i-a)*e=e*(i-a)+(8-e)*min 2 (a-i) by ring]

#print axioms priceNode
#print axioms markerChord
end
end Uniform2754.IncompleteRows
