import Uniform2754IncompleteD1SeedThin
import Uniform2754IncompleteD1QuietMarks

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
set_option Elab.async false

def seedDiag (r : Row) (w c j : ℕ) :=
  if j ≤ 3 then digit w c (seedLive r w j) else 0

def seedPlain (r : Row) (w c j : ℕ) :=
  digit w (j*(r.lanes+1)+c) (seedThin r w) - seedDiag r w c j

theorem seedSplit {r : Row} {b w : ℕ} (ok : seedFits r b = true)
    (hq : r.lanes ≤ 28) (pad : b+58 ≤ w) {j c : ℕ} (hj : j ≤ r.lanes) (hc : c ≤ r.lanes)
    (f : ℕ → ℚ) :
    (∑ k ∈ range (r.lanes+1),
      (↑(k.choose j * digit w c (seedLive r w k)) : ℚ) * f (quietBit 4 k 0 j)) =
      (seedPlain r w c j : ℚ) * f 0 + (seedDiag r w c j : ℚ) * f 1 := by
  let x := fun k : ℕ => k.choose j * digit w c (seedLive r w k)
  have mem := mem_range.mpr (Nat.lt_succ_of_le hj)
  have le : seedDiag r w c j ≤ ∑ k ∈ range (r.lanes+1), x k := by
    apply le_trans (b:=x j)
    · simp only [x,seedDiag,Nat.choose_self,one_mul]
      split <;> omega
    exact single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) mem
  rw [seedPlain,(seedThinRead ok hq pad).2 j c hc,Nat.cast_sub le,sub_mul,Nat.cast_sum,sum_mul]
  by_cases small : j ≤ 3
  · have term (k : ℕ) : (x k : ℚ) * f (quietBit 4 k 0 j) =
        (x k : ℚ) * f 0 + if j = k then (x j : ℚ) * f 1 - (x j : ℚ) * f 0 else 0 := by
      by_cases h : j = k
      · subst k
        simp [quietBit,small]
      simp [quietBit,h]
    change (∑ k ∈ range (r.lanes+1), (x k : ℚ) * f (quietBit 4 k 0 j)) = _
    rw [sum_congr rfl (fun k _ => term k),sum_add_distrib,sum_ite_eq,if_pos mem]
    simp only [x,seedDiag,if_pos small,Nat.choose_self,one_mul]
    ring
  have zero (k : ℕ) : quietBit 4 k 0 j = 0 := if_neg (by omega : ¬(j = k ∧ k ≤ 3))
  simp only [x,zero,seedDiag,if_neg small,Nat.cast_zero,zero_mul,sub_zero,add_zero]

#print axioms seedSplit
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
