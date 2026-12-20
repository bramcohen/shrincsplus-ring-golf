import Uniform2754CarrierFourthRow
import Uniform2754CarrierPathCost

/-! Expand each day-20 charge into slot paths, survivor counts and
the number of direct departures reused by the source. -/
namespace Uniform2754.CarrierDerivative.FourthMenu
open Finset CarrierRawMenu
noncomputable section

def lanes (r : FourthMenu) (L v x l : ℕ) :=
  ∑ i ∈ range (r.a+1), ∑ u ∈ range (r.a-i+1),
    (r.weights i : ℚ) * (r.a-i).choose u * (1/512)^u *
      (l+u).factorial * r.seed L (r.demand-v) x i (l+u)

theorem fee_paths (r : FourthMenu) (L v x : ℕ) (len : r.menu.input.fs.length ≤ 4) :
    r.fee L v x 0 =
      ((paths r.menu.input.fs r.a).map (Ranked.selectPath (v+r.menu.input.e)
        r.menu.input.e (r.lanes L v x))).sum := by
  rw [← Ranked.bucket_sum _ _ _ _ (fun ws hw => (path_length _ _ _ hw).trans_le len)]
  refine sum_congr rfl fun l _ => ?_
  simp only [contract,zero_add,Nat.choose_self,Nat.cast_one,mul_one,lanes]
  rfl

theorem lanes_mono (r : FourthMenu) (L v x l : ℕ) (f : ℕ → ℕ → ℚ)
    (pay : ∀ i ≤ r.a, ∀ u ≤ r.a-i, f i (l+u) ≤ r.seed L (r.demand-v) x i (l+u)) :
    (∑ i ∈ range (r.a+1), ∑ u ∈ range (r.a-i+1),
      (r.weights i : ℚ) * (r.a-i).choose u * (1/512)^u *
        (l+u).factorial * f i (l+u)) ≤ r.lanes L v x l := by
  refine sum_le_sum fun i hi => sum_le_sum fun u hu => ?_
  exact mul_le_mul_of_nonneg_left (pay i (Nat.le_of_lt_succ (mem_range.mp hi))
    u (Nat.le_of_lt_succ (mem_range.mp hu))) (by positivity)

#print axioms fee_paths
#print axioms lanes_mono
end
end Uniform2754.CarrierDerivative.FourthMenu
