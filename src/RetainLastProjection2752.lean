import Uniform2754ChainRimPack

namespace Uniform2754.ChainRimPack.LastProjection2752
open Finset Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1400000

def slice (r : Row) (s l y : ℕ) :=
  r.left.digits^s * r.mid.digits^l * r.right.digits^y

private theorem linear_bound (a : Linear) (h : a.stay + a.follow ≤ 620000) :
    a.poly.eval 1 ≤ 620000 := by
  simpa [Linear.poly] using h

theorem bounded (r : Row) (hr : r.size ≤ 620000) (s l y : ℕ) (h : s+l+y ≤ 28) :
    (r.left.poly^s * r.mid.poly^l * r.right.poly^y).eval 1 ≤ 620000^28 := by
  unfold Row.size at hr
  rw [eval_mul, eval_mul, eval_pow, eval_pow, eval_pow]
  have a := Nat.pow_le_pow_left (linear_bound r.left (by omega)) s
  have b := Nat.pow_le_pow_left (linear_bound r.mid (by omega)) l
  have c := Nat.pow_le_pow_left (linear_bound r.right (by omega)) y
  refine (Nat.mul_le_mul (Nat.mul_le_mul a b) c).trans ?_
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) h

theorem project {A : Type} [Fintype A] (r : A → Row)
    {q j s l y : ℕ} (fit : ∀ i, (r i).size ≤ 620000)
    (pop : (∑ _ : A, (1:ℕ)) ≤ 2025) (hq : q≤28) (h : s+l+y=q) (hj : j≤q) :
    Small.Packed.limb scale (∑ i,(r i).number q) (j+cell q l y) =
      Small.Packed.limb scale (∑ i,slice (r i) s l y) j *
        (q.choose y * (q-y).choose l) := by
  let F := ∑ i, (r i).left.poly^s * (r i).mid.poly^l * (r i).right.poly^y
  have bound : F.eval 1 < scale := by
    simp only [F, eval_finsetSum]
    apply lt_of_le_of_lt (sum_le_sum (g:=fun _ => 1 * 620000^28) ?_)
    · rw [←sum_mul]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ pop) (by unfold scale; decide +kernel)
    intro i _
    rw [one_mul]
    exact bounded _ (fit i) s l y (by omega)
  have e := Small.Packed.polynomial_limb F scale bound j
  simp only [F, eval_finsetSum, eval_mul, eval_pow, Linear.digits_eq, finsetSum_coeff] at e
  have t := batch r (fun _ => 1) fit pop hq h hj
  simp only [one_mul] at t
  unfold slice
  rw [e]
  exact t

end Uniform2754.ChainRimPack.LastProjection2752
