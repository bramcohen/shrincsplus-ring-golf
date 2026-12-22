import Uniform2754LateProductDotPack
import Uniform2754LateProductStep
import Uniform2754LateProductDigits
import Uniform2754LateProductKH

namespace Uniform2754.LateProduct
open Finset
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option exponentiation.threshold 1024

namespace Dot

private theorem scaled (a x p q U : ℚ) (hq : 0 < q) (hu : 0 < U)
    (j t s : ℕ) (hs : s ≤ j) :
    a / U * ((x/q)^(j-s) * premium (p/q) t) * (U * q^(j+1)) =
      a * x^(j-s) * q^s * (if t = 0 then q else p) := by
  rw [div_pow, show q^(j+1) = q^(j-s) * q^s * q by
    rw [← pow_add, Nat.sub_add_cancel hs, pow_succ]]
  unfold premium
  split <;> field_simp

private theorem weight_eq (d : Bank) {X P : ℕ} (hx : d.X = (X:ℚ)/2^22)
    (hp : d.P = (P:ℚ)/2^22) (C : Bool → ℕ) (o : Bool) (j t s : ℕ) (hs : s ≤ j) :
    post d (fun a r => (Digits.get (2^768) (C a) r : ℚ)/2^212) o j t s *
      (2^212 * (scale:ℚ)^(j+1)) = (weight X P (C o) j t s : ℚ) := by
  simp only [post, hx, hp, weight, Digits.get, base, scale, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_ite]
  exact scaled _ _ _ _ _ (by positivity) (by positivity) j t s hs

theorem cell_bound (u b k e l : ℕ) (i : Bool) {X P : ℕ} (C : Bool → ℕ)
    (d : Bank) (hx : d.X = (X:ℚ)/2^22) (hp : d.P = (P:ℚ)/2^22) :
    contraction K u b k i d (fun o s => (Digits.get (2^768) (C o) s : ℚ)/2^212) e l ≤
      (cell u b k e l i X P C : ℚ)/2^212 := by
  let j := k+e+l
  let A := fun o t s => (K u b k e l i o t s : ℚ) *
    post d (fun a r => (Digits.get (2^768) (C a) r : ℚ)/2^212) o j t s
  have eq : (∑ o : Bool, ∑ t ∈ range 3, ∑ s ∈ range (j+1), A o t s) *
      (2^212 * (scale:ℚ)^(j+1)) = (total u b k e l i X P C : ℚ) := by
    have z : total u b k e l i X P C =
        ∑ o : Bool, ∑ t ∈ range 3, ∑ s ∈ range (j+1),
          K u b k e l i o t s * weight X P (C o) j t s := by
      simp only [total, digits_sum, Fintype.sum_bool, j]
      exact add_comm _ _
    rw [z]
    simp only [sum_mul, Nat.cast_sum, Nat.cast_mul]
    refine sum_congr rfl fun o _ => sum_congr rfl fun t _ => sum_congr rfl fun s hs => ?_
    unfold A
    rw [mul_assoc, weight_eq d hx hp C o j t s
      (Nat.le_of_lt_succ (mem_range.mp hs))]
  have hd : 0 < unit b j := by
    unfold unit Alias29.FastRows.radix
    split_ifs <;> positivity
  have hq : 0 < scale := by unfold scale; positivity
  have hle : (total u b k e l i X P C : ℚ) ≤
      (cell u b k e l i X P C : ℚ) * ((unit b j : ℚ) * (scale:ℚ)^(j+1)) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul]
    exact_mod_cast ceil_le (total u b k e l i X P C) (unit b j * scale^(j+1)) (by positivity)
  change (∑ o : Bool, ∑ t ∈ range 3, ∑ s ∈ range (j+1), A o t s) / (unit b j : ℚ) ≤ _
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < (scale:ℚ)^(j+1) by positivity)
  rw [mul_assoc, eq, mul_assoc]
  exact hle

end Dot

theorem dot_bound {n u b k : ℕ} {i : Bool} {X P : ℕ} {C : Bool → ℕ} {W : ℕ}
    (_hn : n ≤ 28) (_hk : k ≤ n) (_hb : b < 8) (ok : dot n u b k i X P C = some W)
    (d : Bank) (hx : d.X = (X:ℚ)/2^22) (hp : d.P = (P:ℚ)/2^22)
    (e l : ℕ) (h : k+e+l ≤ n) :
    contraction K u b k i d (fun o s => (Digits.get (2^768) (C o) s : ℚ)/2^212) e l ≤
      (Digits.get (2^768) W (e+(n-k+1)*l) : ℚ)/2^212 := by
  have eq : Digits.get (2^768) W (e+(n-k+1)*l) = Dot.cell u b k e l i X P C :=
    Dot.dot_get ok h
  rw [eq]
  exact Dot.cell_bound u b k e l i C d hx hp

theorem dotZero_bound {n u k X P : ℕ} {C : Bool → ℕ} {W : ℕ}
    (_hn : n ≤ 28) (_hk : k ≤ n) (ok : dotZero n u k X P C = some W)
    (d : Bank) (hx : d.X = (X:ℚ)/2^22) (hp : d.P = (P:ℚ)/2^22) :
    contraction K u 0 k false d (fun o s => (Digits.get (2^768) (C o) s : ℚ)/2^212) 0 0 ≤
      (Digits.get (2^768) W 0 : ℚ)/2^212 := by
  have eq : Digits.get (2^768) W 0 = Dot.cell u 0 k 0 0 false X P C :=
    Dot.pack_get (m := 1) (f := fun _ => Dot.cell u 0 k 0 0 false X P C) ok 0 (by decide)
  rw [eq]
  exact Dot.cell_bound u 0 k 0 0 false C d hx hp

#print axioms dot_bound
#print axioms dotZero_bound
end Uniform2754.LateProduct
