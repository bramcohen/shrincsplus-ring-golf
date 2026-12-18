import Uniform2754HighSourceOrbitRankJoin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 17000
variable {X Y : Type} [Fintype X] [Fintype Y] (P : RankLaw X) (Q : RankLaw Y)
    (k n h : ℕ) (M : WordMask)

theorem exactRank :
    P.rankCoeff Q k n h M =
    (∑ b : Population X Y k n,P.rankReceipt Q h M b)/n.factorial := by
  let F := fun (r s : ℕ) (b : Population X Y k n) =>
    if r+s=h then P.byPair Q r s b*Masks.ind (P.misses Q b=M) else 0
  have eq (r s : ℕ) : (if r+s=h then difference (P.pairPrice Q k n r s) M else 0) =
      ∑ b,F r s b := by
    by_cases e : r+s=h <;> simp only [F,e,if_true,if_false,sum_const_zero,pairLaw]
  unfold rankCoeff
  simp_rw [eq]
  have ex (r : ℕ) : (∑ s ∈ range (n+1),∑ b,F r s b) =
      ∑ b,∑ s ∈ range (n+1),F r s b := sum_comm
  simp_rw [ex]
  rw [sum_comm]
  exact congrArg (· / (n.factorial:ℚ)) (sum_congr rfl (fun b _ => sumPair P Q h M b))

theorem nonnegative : 0 ≤ P.rankCoeff Q k n h M := by
  rw [exactRank]
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro b _
  exact mul_nonneg (mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => P.ok _)
    (prod_nonneg fun _ _ => Q.ok _)) (indPos _)) (indPos _)
#print axioms exactRank
#print axioms nonnegative
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
