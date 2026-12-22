import Uniform2754OrderedGapEnvelopePoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Capacity
open Contacts Paths Batch Finset Prefix.Mixed Prefix.Mixed.Ending _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000


theorem orient_le (d : Mask) : (∑ x : Masks.Mask, (orientInt d x).toNat) ≤ 8 := by
  have e : ∀ a b c r : Bool, (∑ x : Bool × Bool × Bool × Bool,
      (signProduct ![a,b,c,r] (bitTuple.symm x)).toNat) ≤ 8 := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool]
    decide +kernel
  rw [←Equiv.sum_comp bitTuple.symm]
  simp only [signProductEq]
  have p := bitTuple.symm_apply_apply (masksEquiv d)
  rw [←p]
  exact e _ _ _ _

theorem signed_le (d : Mask) (r Q : ℕ) (f : Fin r → Masks.Mask → ℕ)
    (h : ∀ a x, 16^4 * f a x ≤ Q) :
    (16:ℤ)^4 * (∑ a, ∑ x, orientInt d x * (f a x:ℤ)) ≤ ↑(r * (8 * Q)) := by
  rw [mul_sum]
  have j (a : Fin r) : (16:ℤ)^4 * (∑ x, orientInt d x * (f a x:ℤ)) ≤ ↑(8 * Q) := by
    rw [mul_sum]
    refine le_trans (b := (↑((∑ x, (orientInt d x).toNat) * Q):ℤ)) ?_
      (Int.ofNat_le.mpr (Nat.mul_le_mul_right Q (orient_le d)))
    rw [sum_mul,Nat.cast_sum]
    refine sum_le_sum fun x _ => ?_
    rw [Nat.cast_mul,mul_left_comm]
    exact mul_le_mul (Int.self_le_toNat _) (by exact_mod_cast h a x)
      (by positivity) (by positivity)
  refine le_trans (sum_le_sum fun a _ => j a) ?_
  simp

#print axioms signed_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Capacity
