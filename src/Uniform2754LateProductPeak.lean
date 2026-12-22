import Uniform2754LateProductPeakRaw
import Uniform2754LateProductWeights

namespace Uniform2754.LateProduct
open Short2755.Primary.RootGame.Alias29.Reentry
open Paired Paired.Forest.Single.Prefix
open Paired.Forest.Single.Prefix.Mixed

def Params.bank (a : Params) : Bank :=
  ⟨a.X / (2:ℚ)^22,a.Y / (2:ℚ)^22,a.Z / (2:ℚ)^22,
   a.P / (2:ℚ)^22,a.Q / (2:ℚ)^22,a.R / (2:ℚ)^22⟩

theorem le_upto (f : ℕ → ℕ) (n : ℕ) {k : ℕ} (h : k ≤ n) : f k ≤ upto f n := by
  induction n with
  | zero => rw [show k=0 by omega,upto]
  | succ n ih =>
    rw [upto]
    by_cases hk : k = n+1
    · rw [hk]; exact le_max_right _ _
    exact le_max_of_le_left (ih (by omega))

theorem peak_le {n u c j r p q z : ℕ} (o : Bool) (a : Params)
    (hr : r ≤ n) (hp : p ≤ 1) (hq : q ≤ 1) (hz : z ≤ 1) (h : p+q+z ≤ r) :
    ceilRatio (atProfile n u c j o r p q z * 2^(20+22*(r+p+q+z)))
      (divisor a r p q z) ≤ peak n u c a j o := by
  unfold peak
  refine le_trans ?_ (le_upto _ _ hr)
  refine le_trans ?_ (le_upto _ _ hp)
  refine le_trans ?_ (le_upto _ _ hq)
  refine le_trans ?_ (le_upto _ _ hz)
  rw [if_pos h]

def pay (a : Bank) (r p q z : ℕ) :=
  a.X^r * a.P^p * a.Q^q * a.R^z

theorem pay_eq (a : Params) (r p q z : ℕ) :
    pay a.bank r p q z = (divisor a r p q z : ℚ) / 2^(22*(r+p+q+z)) := by
  simp only [pay,Params.bank,divisor,div_pow,div_mul_div_comm,Nat.cast_mul,
    Nat.cast_pow,← pow_mul,← pow_add,Nat.mul_add]

theorem ceiling_ge (x d : ℕ) (hd : 0 < d) : x ≤ ceilRatio x d * d := by
  have h := Nat.mod_add_div (x+(d-1)) d
  have s := Nat.mod_lt (x+(d-1)) hd
  rw [Nat.mul_comm,ceilRatio]
  omega

theorem peak_upper {n u c j r p q z : ℕ} (o : Bool) (a : Params)
    (ha : a.bank.valid) (hr : r ≤ n) (hp : p ≤ 1) (hq : q ≤ 1) (hz : z ≤ 1)
    (h : p+q+z ≤ r) :
    (atProfile n u c j o r p q z : ℚ) / 2^192 ≤
      (peak n u c a j o : ℚ) / 2^212 * pay a.bank r p q z := by
  have hd : 0 < divisor a r p q z := by
    have pos : 0 < pay a.bank r p q z := by
      obtain ⟨hx,_,_,hp',hq',hr'⟩ := ha
      unfold pay
      positivity
    rw [pay_eq] at pos
    by_contra! bad
    rw [show divisor a r p q z = 0 by omega] at pos
    simp at pos
  have hi := (ceiling_ge _ _ hd).trans
    (Nat.mul_le_mul_right _ (peak_le (u:=u) (c:=c) (j:=j) o a hr hp hq hz h))
  have hq' : (atProfile n u c j o r p q z : ℚ) * 2^(20+22*(r+p+q+z)) ≤
      (peak n u c a j o : ℚ) * divisor a r p q z := by exact_mod_cast hi
  rw [pay_eq,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hq' (show (0:ℚ) ≤ 2^192 by positivity))
  rw [pow_add]
  exact le_of_eq (by ring)

#print axioms peak_upper
end Uniform2754.LateProduct
