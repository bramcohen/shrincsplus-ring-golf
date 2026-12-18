import Alias29ContactsPairThin
import Alias29ContactsPairFreeRank
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 10800
variable (u b k : ℕ) (n : Bool → ℕ) (m : Mask) (v : Bool)
def fullCoeff (s : ℕ) :=
  let R := freeCode u b k n m v 1+1
  unpack R (freeCode u b k n m v R) s

theorem coveredFull (s : ℕ) (h : s < populationSize k n + 1) :
    fullCoeff u b k n m v s = ∑ d, unitCoeff u b k n m v d s := by
  let W (e : FullEvidence u b k n m) := ∑ d, whole u b k n m v d e
  have c (R : ℕ) : freeCode u b k n m v R = pack R W (indexOf u b k n m) := by
    rw [←natTotal]
    simp only [packedWhole,pack,W,sum_mul]
    rw [sum_comm]
  simp only [fullCoeff,c,recoverWhole _ _ _ _ _ _ _ _ h]
  rw [recover _ _ _ _ (indexBound _ _ _ _ _) (by simp [pack]) s h]
  unfold atDegree W
  rw [sum_comm]

theorem unitLe (d : Mask) (s : ℕ) (h : s < populationSize k n + 1) :
    unitCoeff u b k n m v d s ≤ fullCoeff u b k n m v s := by
  rw [coveredFull _ _ _ _ _ _ _ h]
  apply single_le_sum _ (mem_univ d); intro x _;exact Nat.zero_le _

theorem diffLe (d : Mask) (s : ℕ) (h : s < populationSize k n + 1) :
    (unitCoeff u b k n m false d s:ℚ) - unitCoeff u b k n m true d s ≤
    (fullCoeff u b k n m false s:ℚ) - fullCoeff u b k n m true s := by
  rw [coveredFull _ _ _ _ _ _ _ h,coveredFull _ _ _ _ _ _ _ h,Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib]
  apply single_le_sum _ (mem_univ d)
  intro i _
  exact sub_nonneg.mpr (by exact_mod_cast thinSmaller u b k n m i s h)
#print axioms diffLe
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
