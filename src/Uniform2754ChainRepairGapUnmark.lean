import Uniform2754ChainRepairGapStencil
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Single
variable {n u c b : ℕ} {f : Bits 4} {g : Fin n → Status} {m : Mask}
    {l : Labeling m (Fin n)}

theorem unmark (a : Fin n → Choice) (j : Fin n) (g : Status) :
    shortCost u b c g false (a j) =
      shortCost u b c g (mark4 a j) (a j) * (if four a j then 4 else 1) := by
  by_cases e : four a j
  · have h := e.1
    have dd : (a j).shape≠.dark := by
      generalize a j=q at h ⊢
      cases q with
      | plain r => exact (plainSmall r h).elim
      | muted i o b => simp [Choice.shape]
    simp only [shortCost,mark4,e,dd,if_false,if_true,decide_true,cost,prepaid,h,
      Bool.false_eq_true,Nat.cast_one,Nat.cast_ofNat]
    split <;> ring
  simp [mark4,e]

def discount (m : Mask) : ℚ := if m.Nonempty then 4 else 1

theorem unmarked (x : Choices g u b f (role l)) :
    ∏ j,shortCost u b c (g j) false (picked x j) =
      branchFee u b c g (picked x) * discount m := by
  simp_rw [unmark (u:=u) (b:=b) (c:=c) (picked x)]
  rw [prod_mul_distrib,branchFee]
  refine congrArg (_ * ·) ?_
  rw [←prod_filter]
  unfold discount
  split
  · rename_i h
    obtain ⟨a,t⟩ := existsFour (picked x) ((actualFour x).mpr h)
    have eq : univ.filter (four (picked x))={a} := by
      ext j
      rw [mem_filter,mem_singleton]
      exact ⟨fun y => onlyFour x j a y.2 t,fun e => e.symm ▸ ⟨mem_univ _,t⟩⟩
    rw [eq,prod_singleton]
  rename_i h
  have eq : univ.filter (four (picked x))=∅ := eq_empty_iff_forall_notMem.mpr
    (fun j y => h ((actualFour x).mp ⟨j,(mem_filter.mp y).2.1⟩))
  rw [eq,prod_empty]
#print axioms unmarked
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
