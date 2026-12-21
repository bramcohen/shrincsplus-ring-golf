import Uniform2754IncompleteD1ScatterCheck

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (guard)
namespace Scatter

theorem countPay (xs : List ℕ) (m : ℕ) (lt : ∀ i ∈ xs, i < m) (pay : ℕ → ℚ) :
    (xs.map pay).sum = ∑ d ∈ range m, (xs.count d : ℚ) * pay d := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih (fun i hi => lt i (List.mem_cons_of_mem _ hi))]
    have eq (d : ℕ) : (((x::xs).count d) : ℚ) * pay d =
        (if d = x then pay d else 0) + (xs.count d : ℚ) * pay d := by
      rw [List.count_cons]
      by_cases same : d = x
      · simp [same,add_mul,add_comm]
      simp [same,Ne.symm same]
    rw [sum_congr rfl (fun d _ => eq d),sum_add_distrib]
    simp [mem_range,lt x (by simp)]

theorem scatterPay {b k n w x t : ℕ} {p : ℕ → Scatter} {routes : ℕ → List ℕ}
    (hb : 0 < b) (room : weightSum k p < 2^b) (ok : check b k p routes n = true)
    (hw : 0 < w) (ht : t ≤ w) (src : guard w n t x = true)
    (cap : weightSum k p * 2^t < 2^w) (m : ℕ)
    (lt : ∀ j < n, ∀ i ∈ routes j, i < m) (pay : ℕ → ℚ) :
    (∑ j ∈ range n, (digit w j x : ℚ) * ((routes j).map pay).sum) =
      ∑ d ∈ range m, (digit w d (packed w n k p x) : ℚ) * pay d := by
  simp only [checkedRead hb room ok hw ht src cap,Nat.cast_sum,Nat.cast_mul,sum_mul]
  rw [sum_comm (s:=range m)]
  apply sum_congr rfl
  intro j hj
  rw [countPay _ m (lt j (mem_range.mp hj)),mul_sum]
  apply sum_congr rfl
  intro d _
  rw [←mul_assoc,mul_comm (digit w j x : ℚ)]

#print axioms scatterPay
end Scatter
end Uniform2754.D1.Fresh
