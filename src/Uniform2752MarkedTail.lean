import Uniform2752SpillTail

/-!
# A count tail intersected with a common event

For the 13-center term of docs/reduction/LargePhysical2752.md §4.
The same mark can depend on every label. Each prescribed subset must
be priced jointly with that mark, so independence of the two events
is unnecessary.
-/
set_option autoImplicit false

namespace Uniform2752.Spill
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}

theorem marked_tail (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i)
    (mark : (Fin q → ι) → Prop) [DecidablePred mark]
    (B : Fin q → Finset ι) (m : ℕ) {r : ℚ}
    (price : ∀ S ∈ powersetCard m (univ : Finset (Fin q)),
      ∑ x : Fin q → ι, piWt w x * ind (mark x) * ind (S ⊆ hits B x) ≤ r) :
    ∑ x : Fin q → ι, piWt w x * ind (mark x) * ind (m ≤ (hits B x).card) ≤
      (q.choose m : ℚ) * r := by
  let v (x : Fin q → ι) := piWt w x * ind (mark x)
  have nn (x : Fin q → ι) : 0 ≤ v x := by
    apply mul_nonneg (prod_nonneg fun l _ => hw (x l))
    unfold ind
    split <;> norm_num
  calc
    _ ≤ ∑ x : Fin q → ι, v x * ∑ S ∈ powersetCard m univ, ind (S ⊆ hits B x) := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (nn x)
      simpa only [prod_ind] using ind_le_subsets B x m
    _ = ∑ S ∈ powersetCard m (univ : Finset (Fin q)),
          ∑ x : Fin q → ι, v x * ind (S ⊆ hits B x) := by
      simp_rw [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _S ∈ powersetCard m (univ : Finset (Fin q)), r := sum_le_sum price
    _ = _ := by rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Uniform2752.Spill
-- probe 1231a
