import Uniform2754OrdinaryHistoryProbeMasks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


namespace Panel
variable {A : Type} [Fintype A] (bad x : Mask)
def signAt (S : Finset (Fin 4)) :=
  (∏ d ∈ S,if bad d then (1:ℚ) else -1) *
    ∏ d ∈ univ \ S,if bad d then (0:ℚ) else 1

def silentAt (S : Finset (Fin 4)) := ∏ d ∈ S,Masks.ind (¬x d)

theorem finishSplit :
    Masks.ind (finished bad x) =
    ∑ S ∈ univ.powerset,signAt bad S * silentAt x S := by
  have h (d : Fin 4) : Masks.ind (x d ↔ ¬bad d) =
      (if bad d then (1:ℚ) else -1)*Masks.ind (¬x d) +
      (if bad d then (0:ℚ) else 1) := by
    by_cases a : bad d <;> by_cases b : x d <;> norm_num [a,b,Masks.ind]
  rw [finished,Masks.allProduct]
  simp_rw [h]
  rw [Finset.prod_add]
  apply sum_congr rfl
  intro S _
  rw [prod_mul_distrib,signAt,silentAt,mul_right_comm]

theorem jointSilence {n : ℕ} (f : Fin n → Mask) (S : Finset (Fin 4)) :
    silentAt (fun d => x d ∨ ∃ h,f h d) S =
    silentAt x S * ∏ h,silentAt (f h) S := by
  have h (d) : Masks.ind (¬(x d ∨ ∃ i,f i d)) =
      Masks.ind (¬x d) * ∏ i,Masks.ind (¬f i d) := by
    rw [←Masks.allProduct]
    simp only [not_or,not_exists,Masks.ind]
    split_ifs <;> simp_all
  unfold silentAt
  simp_rw [h]
  rw [prod_mul_distrib,prod_comm (s:=S) (t:=univ)]

def signedMask (n : ℕ) (f : Fin n → A → Mask) :=
  ∑ S ∈ univ.powerset,(signAt bad S * silentAt x S) *
    ∏ h,avg (fun z => silentAt (f h z) S)

theorem maskSeries (n : ℕ) (f : Fin n → A → Mask) :
    iterate bad n f x = signedMask bad x n f := by
  rw [foldMasks]
  simp_rw [finishSplit,jointSilence,←mul_assoc]
  unfold avg
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro S _
  rw [←mul_sum,mul_div_assoc]
  apply congrArg (fun z => signAt bad S * silentAt x S * z)
  unfold avg
  rw [prod_div_distrib,Fintype.prod_sum (fun h z => silentAt (f h z) S)]
  simp only [Fintype.card_fun,Nat.cast_pow,prod_const,card_univ]

#print axioms maskSeries
end Panel
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
