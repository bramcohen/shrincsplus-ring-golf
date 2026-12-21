import Uniform2754LateExactPrefixCount
import Alias29FastRowsProof
import Uniform2754LateWeightedTargets

/-! Use the existing packed digit histogram for each masked count. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank
open _root_.Alias29.Alphabet

theorem digit_eq (b : ℕ) (z : Index b) (i : Fin 4) :
    Paths.digitAt b z (4*b+i.val) = digit (Prefix.Exact.entry b z) i.val := by
  simp only [Paths.digitAt,Nat.add_mod,Nat.mul_mod_right,zero_add,
    Nat.mod_eq_of_lt i.isLt]
  rfl

theorem fastBelow_eq (b : ℕ) (z : Index b) (m : ℕ) :
    fastBelow b (Prefix.Exact.entry b z) m = below b (Prefix.Exact.entry b z) m := by
  let f : Fin 4 → ℕ := fun i => threshold b (Prefix.Exact.entry b z) m i.val
  have hf (i : Fin 4) : f i ≤ Paths.cap b + 1 := by
    unfold f threshold
    split
    · rw [←digit_eq]
      exact Nat.le_succ_of_le (Paths.bounded _ _ _)
    · exact le_rfl
  unfold fastBelow
  rw [Paths.cntFast]
  change Paths.cnt b (f 0) (f 1) (f 2) (f 3) = _
  rw [Paths.cnt_eq _ f hf,Paths.exactCount b f hf,below_eq]
  have aux (y : Index b) :
      y ∈ RankMask.below (wins b) z (dates m) ↔
        ∀ i : Fin 4, m.testBit i → digit (Prefix.Exact.entry b y) i.val < digit (Prefix.Exact.entry b z) i.val := by
    simp only [RankMask.below,Finset.mem_filter,Finset.mem_univ,true_and,mem_dates,wins,not_le]
  apply congrArg Finset.card
  ext y
  refine Iff.trans ?_ (aux y).symm
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  apply forall_congr'
  intro i
  have bound := Paths.bounded b y (4*b+i.val)
  erw [digit_eq b y i] at bound ⊢
  cases e : m.testBit i
  · simp only [f,threshold,e,Bool.false_eq_true,if_false,false_implies,iff_true]
    exact Nat.lt_succ_of_le bound
  · simp [f,threshold,e]

#print axioms fastBelow_eq
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
