import Uniform2754HighSourceOrbitRankMode
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
namespace Digits
variable {X : Type} [Fintype X] (D : Digits X)

def delta (k n h : ℕ) (M : WordMask) :=
  D.compiled k n h ∅ M - D.packed k n h M

theorem deltaEq (k n h : ℕ) (M : WordMask) :
    D.delta k n h M =
    (∑ b : Population (Old X) (New X) k n,
      if clear M b.2 then 0 else (D.centered 0).rankReceipt (D.arrived ∅) h M b)/n.factorial := by
  rw [delta,compileEq,packedEq,exactRank,exactRank,←sub_div,←sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro b _
  rw [restrictedReceipt]
  split <;> simp

theorem deltaPos (k n h : ℕ) (M : WordMask) : 0 ≤ D.delta k n h M := by
  rw [deltaEq]
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro b _
  split
  · exact le_rfl
  exact mul_nonneg (mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => (D.centered 0).ok _)
    (prod_nonneg fun _ _ => (D.arrived ∅).ok _)) (indPos _)) (indPos _)

theorem totalEq (k n h : ℕ) (M : WordMask) :
    D.delta k n h M + D.packed k n h M = D.compiled k n h ∅ M :=
  sub_add_cancel _ _
#print axioms deltaEq
#print axioms deltaPos
#print axioms totalEq
end Digits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
