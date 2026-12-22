import Uniform2754OrderedGapEnvelopeOffers
import Uniform2754OrderedGapEnvelopeSigns
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Capacity
open Contacts Paths Batch Finset Prefix.Mixed Prefix.Mixed.Ending _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000


theorem long_entry (u b k x y : ℕ) (m d : Mask) :
    (16:ℤ)^4 * ((if m.Nonempty then 1 else 4 : ℤ) *
      rankEval u b k (counts x y) false 1 (masksEquiv m) (masksEquiv d)) ≤
    ↑(radix b * (8 * (4 * envelope b k x y (masksEquiv m)))) := by
  rw [←rankEvalEq,integralCode]
  let w : ℕ := if m.Nonempty then 1 else 4
  let f := fun (a : Fin (radix b)) (z : Masks.Mask) =>
    w * codeTerm u b k (counts x y) m false (testRank b a z) 1
  have e (a z) : 16^4 * f a z ≤ 4 * envelope b k x y (masksEquiv m) := by
    unfold f
    rw [manualEq _ _ _ _ _ _ _ _ (testBound b a z),mul_left_comm]
    exact Nat.mul_le_mul (by unfold w; split <;> decide)
      (manual_le u b k (counts x y) _ (testBound b a z) (masksEquiv m))
  have r := signed_le d _ _ f e
  simp only [f,w,Nat.cast_mul,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_one] at r
  simpa only [mul_sum,Nat.cast_mul,Nat.cast_ofNat,mul_left_comm (if m.Nonempty then 1 else 4 : ℤ) (orientInt d _)] using r

theorem short_entry (u : ℕ) (b : Fin 11) (c k x y : ℕ) (m d : Mask) (hc : c < 4) :
    (16:ℤ)^4 * compactTotal b c u k (counts x y) m 1 d ≤
    ↑(radix b.val * (8 * (4 * envelope b.val k x y (masksEquiv m)))) := by
  let p := counts x y
  have h (s : Quad) (_ : ∀ j,s j ≤ cap b.val+1) :
      compactEntry b c u k p m 1 d s (markSlot b.val s) =
        compactEntry b c u k p m 1 d ![s 0,s 1,s 2,s 3] (markSlot b.val ![s 0,s 1,s 2,s 3]) := by
    have e : (![s 0,s 1,s 2,s 3] : Quad) = s := by funext i;fin_cases i <;> rfl
    rw [e]
  unfold compactTotal
  rw [←projectBounded b.val (compactEntry b c u k p m 1 d) _ h]
  let w : ℕ := if m.Nonempty then 1 else 4
  let f := fun (a : Fin (radix b.val)) (z : Masks.Mask) =>
    w * compact b c u k p (Prefix.Mixed.Ending.clipped b c (testRank b.val a z)) 1 (masksEquiv m)
  have e (a z) : 16^4 * f a z ≤ 4 * envelope b.val k x y (masksEquiv m) := by
    unfold f
    rw [mul_left_comm]
    refine Nat.mul_le_mul (by unfold w;split <;> decide)
      (compact_le b c u k p _ hc ?_ (masksEquiv m))
    intro i
    unfold Prefix.Mixed.Ending.clipped
    split
    · exact testBound b.val a z i
    exact le_rfl
  simpa only [compactEntry,f,w,Nat.cast_mul,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_one]
    using signed_le (fixedMask c d) _ _ f e

#print axioms long_entry
#print axioms short_entry
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Capacity
