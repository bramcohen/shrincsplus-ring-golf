import Uniform2754ChainRepairGapOriginMulti
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {n u k : ℕ} {s : Summary}



def originTwo (k a : ℕ) : ℤ :=
  if ha : a < radix 0 then
    diff2 (fun x y => (amountTwo ⟨a,ha⟩ x y : ℤ)^k)
  else 0

theorem originSum_two (k : ℕ) : originSum 2 k = isum (originTwo k) 255 := by
  rw [← isum_range, ← Fin.sum_univ_eq_sum_range]
  unfold originSum
  refine sum_congr rfl ?_
  intro a _
  rw [signsTwo (fun z => (rootNumerator 2 a z : ℤ)^k)]
  change _ = originTwo k a.val
  rw [originTwo,dif_pos a.isLt]
  simp only [countTwo]

#print axioms originSum_two

def originThree (k a : ℕ) : ℤ :=
  if ha : a < radix 0 then
    diff3 (fun x y z => (amountThree ⟨a,ha⟩ x y z : ℤ)^k)
  else 0

theorem originSum_three (k : ℕ) : originSum 3 k = isum (originThree k) 255 := by
  rw [← isum_range, ← Fin.sum_univ_eq_sum_range]
  unfold originSum
  refine sum_congr rfl ?_
  intro a _
  rw [signsThree (fun z => (rootNumerator 3 a z : ℤ)^k)]
  change _ = originThree k a.val
  rw [originThree,dif_pos a.isLt]
  simp only [countThree]

#print axioms originSum_three
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
