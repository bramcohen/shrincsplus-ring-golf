import Uniform2754ChainRepairGapClipShort
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Single
variable {n u c : ℕ} {g : Fin n → Status} {p : Pick (Fin n)}

theorem emptyBill : ∀ m : Mask,slotMass 0 0 m = if m.Nonempty then 0 else 4 := by decide +kernel

theorem zeroShort (b : Fin 11) (hc : c<4) (i : Bool) (V : ℕ → ℚ)
    (h : weight g u b.val p ≠ 0) (r : Restrict b.val g) (hn : ∀ a,0 ≤ V a)
    (lo : load p false+load p true = 0) :
    shortCell u n b c (atAge b.val g 0).card i V (load p false) (load p true) ≤
      V ((atAge b.val g 0).card + load p false + load p true) := by
  rw [shortCell,countsLoad]
  let v := V ((atAge b.val g 0).card + load p false + load p true)
  have pos : 0 ≤ v := hn _
  refine le_trans ?_ (avgConst (A:=Bits 4) v).le
  apply avgMono
  intro f
  have cost : (∑ d : Mask,if d=∅ then v else 0) ≤ v := by simp
  refine le_trans (sum_le_sum ?_) cost
  intro d _
  rw [Masks.ind]
  split
  · rename_i fit
    have ne : (needMask i d).Nonempty ∨ d=∅ := by
      by_cases e : d=∅
      · exact .inr e
      obtain ⟨a,t⟩ := nonempty_iff_ne_empty.mpr e
      have small := fit a t
      refine .inl ⟨⟨a.val+1,by omega⟩,?_⟩
      simp only [needMask,mem_filter,mem_univ,true_and,if_neg (by omega : a.val+1 ≠ 0)]
      simpa using t
    rw [one_mul]
    refine (bypass c (stencil b.val f) d (needMask i d) V h r hn).trans
      ((mul_le_mul_of_nonneg_left (tallyBound hc _) pos).trans ?_)
    rw [show load p false=0 by omega,show load p true=0 by omega,emptyBill]
    split_ifs <;> norm_num <;> first | exact pos | tauto
  rw [zero_mul]
  split <;> simp [pos]
#print axioms zeroShort
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
