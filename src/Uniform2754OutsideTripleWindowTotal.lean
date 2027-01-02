import Uniform2754OutsideTripleTensorPrice
import Uniform2754OutsideTripleWindowBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
noncomputable section
open Finset Contacts Batch
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

def reduction (j n : ℕ) : ℚ := if j ≤ 10 then 678/1000000 + 2*n/2047 else 1

def bill : Rates := fun k i =>
  ((i.val+1).descFactorial 3:ℚ) *
    (Load.unitCap k * ∑ j, pointCap j k * reduction j.val (i.val+1)) *
    (2050/2048)^3 * guardOnly (i.val+1)

theorem numeric : tableCost bill * 10^6 ≤ 237771042470956699707790501892 := by decide +kernel
end
noncomputable section
open Finset Contacts Batch Paths Returns Tensor
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

section
variable {n : ℕ} (k : Fin 3) (j : ℕ) (r : Ticket) (v : Names n)
theorem bookedBound (hj : j ≤ 27) :
    avg (booked k j r v) ≤
    guardFactor k j v.1 * (avg fun a => Masks.ind (guardEvent k n a r)) := by
  have ht (i) : time j v.1 i ≤ 29 := by
    have l := (shapes v.1).1
    have u := (shapes v.1).2.1
    fin_cases i <;> simp [time] <;> omega
  have one (i) : ∀ x y, req k j r v.1 i x → req k j r v.1 i y → x=y := by
    intro x y hx hy
    fin_cases i <;> exact determined hx hy
  have H := singleAssignment k r v.2 _ _ ht one
  let d := fun i => marginal k (time j v.1 i) * (2050/2048)
  have e : (∏ i,d i) = guardFactor k j v.1 := by
    rw [Fin.prod_univ_three]
    change marginal k (j+1+far v.1) * (2050/2048) * (marginal k (j+1+1) * (2050/2048)) *
      (marginal k (j+1+near v.1) * (2050/2048)) = _
    unfold guardFactor Returns.coarse
    ring
  rw [←e]
  refine le_trans (avgMono ?_) H
  intro x
  unfold booked
  rw [serves_iff]
  by_cases h : (∀ i,assigned k j r v i (x i)) ∧ guardEvent k n x r
  · have b : ∀ i,req k j r v.1 i ((Event.path k (x (v.2 i))).site (time j v.1 i)) := by
      intro i
      fin_cases i
      · exact ((h.1 _).1 rfl).2.2
      · exact ((h.1 _).2.1 rfl).2.2
      exact ((h.1 _).2.2 rfl).2.2
    unfold Masks.ind
    rw [if_pos h,if_pos h.2,if_pos b,one_mul]
  rw [show Masks.ind ((∀ i,assigned k j r v i (x i)) ∧ guardEvent k n x r) = 0 by unfold Masks.ind; rw [if_neg h]]
  exact mul_nonneg (indNN _) (indNN _)
end

theorem bound {n : ℕ} (k : Fin 3) (j : ℕ) (v : Names n) (hj : j ≤ 27) (hn : n ≤ 28) :
    pinCost j k v ≤ Load.unitCap k * (Returns.coarse j k v.1 * reduction j n) *
      (2050/2048)^3 * guardOnly n := by
  have b (r : Ticket) : (avg fun a => Masks.ind (pins j k a r v)) ≤
      (reduction j n * guardFactor k j v.1) * avg (fun a => Masks.ind (guardEvent k n a r)) := by
    unfold reduction
    split
    · rename_i h
      rw [mul_assoc]
      exact (pinMean h hn r v).trans (mul_le_mul_of_nonneg_left (bookedBound k j r v hj)
        (by positivity))
    rw [one_mul]
    exact groupBound k j r v hj
  have h : pinCost j k v ≤ (reduction j n * guardFactor k j v.1) * occurrenceCost guardEvent k n := by
    rw [pinCost,occurrenceCost,avgTimes,avgTimes (Load.unitCap k)
      (fun a => avg (fun r => Masks.ind (guardEvent k n a r))),
      mul_left_comm ((reduction j n * guardFactor k j v.1)),Paired.swapAvg,Paired.swapAvg
        (fun a r => Masks.ind (guardEvent k n a r)),←avgTimes ((reduction j n * guardFactor k j v.1))]
    exact mul_le_mul_of_nonneg_left (avgMono b) (Load.capPos _)
  have nn : 0 ≤ (reduction j n * guardFactor k j v.1) := by unfold reduction guardFactor Returns.coarse marginal; split <;> positivity
  refine h.trans ((mul_le_mul_of_nonneg_left (pureGuard k n) nn).trans_eq ?_)
  unfold guardFactor
  ring

def newRow (j : Fin 44) : Rates := fun k i => ((i.val+1).descFactorial 3:ℚ) * (Load.unitCap k * (pointCap j k * reduction j.val (i.val+1))) * (2050/2048)^3 * guardOnly (i.val+1)

theorem newBound (j : Fin 44) : tableCost (ordered j) ≤ tableCost (newRow j) := by
  apply tableMono
  intro k i
  by_cases h : 3 ≤ i.val+1
  · by_cases t : inRange j
    · have tt : 1 ≤ j.val ∧ j.val ≤ 27 := t
      simp only [ordered,newRow,pointCap,dif_pos h,if_pos t,if_pos tt]
      rw [mul_assoc ((_:ℕ):ℚ),mul_assoc ((_:ℕ):ℚ)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [sum_mul,mul_sum,sum_mul,sum_mul]
      apply sum_le_sum
      intro s _
      split
      · exact bound _ _ _ t.2 (by omega)
      rename_i bad
      have no (a : Bucket (i.val+1)) (r : Ticket) :
          ¬pins j.val k a r (s,firstThree h) :=
        fun e => bad ⟨originAge e.2.1,originAge e.2.2.2⟩
      simp [pinCost,no,Masks.ind,avgConst]
    have tt : ¬(1 ≤ j.val ∧ j.val ≤ 27) := t
    simp only [ordered,newRow,pointCap,if_neg t,dif_pos h,if_neg tt,mul_zero,zero_mul,le_refl]
  simp only [ordered,newRow,dif_neg h,Nat.descFactorial_of_lt (by omega : i.val+1<3),
    Nat.cast_zero,zero_mul,le_refl]

theorem billBound : totalOrdered ≤ tableCost bill := by
  apply (sum_le_sum (s := univ) fun j _ => newBound j).trans_eq
  unfold tableCost newRow bill
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_sum,sum_mul,mul_sum]

theorem checked : totalOrdered * 10^6 ≤ 237771042470956699707790501892 :=
  (mul_le_mul_of_nonneg_right billBound (by norm_num : (0:ℚ) ≤ 10^6)).trans numeric
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
