import Counts
import Ledger
namespace Return2049
open Finset

-- Missing prior contacts and a prefix filter may only remove terms.
theorem returnBound (d : ℤ) (hd : -11 ≤ d ∧ d ≤ 11 ∧ d ≠ 0)
    (u : ℕ) (hu : u < 64) (f : ℕ → ℚ) (hn : ∀ i, 0 ≤ f i)
    (hm : ∀ x y, ¬touch x 4 → late x = late y → f x ≤ f y)
    (hz : ∀ x, ¬active x → f x = 0)
    (p : Fin 512 → ℚ) (hp : ∀ v, p v ≤ 1/512) :
    (∑ v, p v * f (start d 512 u + v.val)) ≤
    16 * (∑ m ∈ pool 8, f m)/(8*1944) := by
  let l := start d 512 u
  have h := thirdPrice l (third d hd u hu) f hn hm
  have e : (∑ m ∈ pool 8, f m) = ∑ m ∈ Ico 8 16392, f m := by
    apply sum_subset (filter_subset _ _)
    intro i hi hno
    exact hz i (fun a => hno (mem_filter.mpr ⟨hi,a⟩))
  rw [e]
  refine le_trans ?_ h
  rw [div_eq_mul_inv, sum_mul]
  apply sum_le_sum
  intro v _
  rw [mul_comm (p v)]
  exact mul_le_mul_of_nonneg_left (by simpa using hp v) (hn _)

-- Discharge the last comparison once the two recurrence inequalities are linked.
theorem ratio30 (ring leader : ℚ)
    (hr : ring * 2^184 ≤ 39336314665156954673012702467921 +
        7194688249008254921 + 8275274480879521)
    (hl : 893565248558872529987221187927305 ≤ leader * 2^184) :
    22716*ring ≤ 1000*leader := by
  have h := q30
  unfold row at h
  norm_num at hr hl
  linarith

#print axioms returnBound
#print axioms ratio30
end Return2049
