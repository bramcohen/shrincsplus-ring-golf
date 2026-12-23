import Uniform2754ChainRimSigned

/-! UNTESTED. With the split fixed, only the rank axis needs packing.
The multinomial factor is applied after unpacking the coefficient. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.RankSlice
open Finset Polynomial _root_.Uniform2754.ChainRimPack
noncomputable section
set_option maxHeartbeats 2400000

def product (k l t : ℕ) (r : LineTriple) :=
  r.left.digits^k * r.mid.digits^l * r.right.digits^t

private theorem mass (r : LineTriple) (k l t : ℕ) (hr : r.size ≤ 620000) :
    (r.left.poly^k * r.mid.poly^l * r.right.poly^t).eval 1 ≤ 620000^(k+l+t) := by
  simp only [eval_mul, eval_pow, Linear.poly, eval_add, eval_C, eval_X, mul_one]
  rw [pow_add, pow_add]
  unfold _root_.Uniform2754.ChainRimPack.Row.size at hr
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _))
    (Nat.pow_le_pow_left (by omega) _)

theorem extract {A : Type} [Fintype A] (r : A → LineTriple)
    {q j k l t : ℕ} (fit : ∀ i, (r i).size ≤ 620000)
    (pop : (∑ _ : A, (1:ℕ)) ≤ 2025) (hq : q ≤ 28) (h : k+l+t=q) (hj : j ≤ q) :
    wordLimb (∑ i, product k l t (r i)) j * (q.choose t * (q-t).choose l) =
      wordLimb (∑ i, (r i).number q) (j+cell q l t) := by
  let F := ∑ i, (r i).left.poly^k * (r i).mid.poly^l * (r i).right.poly^t
  have bound : F.eval 1 < _root_.Uniform2754.ChainRimPack.scale := by
    simp only [F, eval_finsetSum]
    apply lt_of_le_of_lt (sum_le_sum (g:=fun _ => 1 * 620000^28) ?_)
    · rw [← sum_mul]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ pop) (by unfold _root_.Uniform2754.ChainRimPack.scale; decide +kernel)
    intro i _
    rw [one_mul]
    exact (mass (r i) k l t (fit i)).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have thin := _root_.Uniform2754.Small.Packed.polynomial_limb F _root_.Uniform2754.ChainRimPack.scale bound j
  simp only [F, eval_finsetSum, eval_mul, eval_pow, Linear.digits_eq, finsetSum_coeff] at thin
  have full := batch r (fun _ => 1) fit pop hq h hj
  simp only [one_mul] at full
  rw [wordEq, wordEq, full]
  unfold product
  rw [thin]

#print axioms extract
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.RankSlice
