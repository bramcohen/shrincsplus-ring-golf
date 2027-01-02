import Uniform2754OutsideTripleTensorPrice
import Uniform2754OutsideTriplePrefixSlot
import Uniform2754OutsideTripleFutureDirect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Prefix
noncomputable section
open Finset Contacts Batch
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

def reduction (j n : ℕ) : ℚ := if j ≤ 13 then 1/3700 + 2*n/2047 else 4*(n * (1 / ((2^22 / 2049 : ℕ):ℚ)) + 3 * (1 / ((2^min 22 (j+1) / 2049 : ℕ):ℚ)))

def bill : Rates := fun k i =>
  ((i.val+1).descFactorial 3:ℚ) *
    (Load.unitCap k * ∑ j, pointCap j k * reduction j.val (i.val+1)) *
    (2050/2048)^3 * guardOnly (i.val+1)

theorem numeric : tableCost bill * 10^6 ≤ 29480967718496930093587635404 := by decide +kernel
end
noncomputable section
open Finset Contacts Batch Function Tensor Paths Repair
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 25000
variable {n : ℕ} {k : Fin 3} {j : ℕ} {r : Ticket}

def price (j n : ℕ) : ℚ := 4 * (n * cost 22 + 3 * cost (min 22 (j+1)))

theorem mean (hj : 14 ≤ j) (top : j ≤ 27) (r : Ticket) (v : Names n) :
    (avg fun a => Masks.ind (pins j k a r v)) ≤ price j n * avg (booked k j r v) := by
  let W := booked k j r v
  have nn : ∀ a,0 ≤ W a := fun _ => indNN _
  let B (z : Fin n × Bool × Bool) (a : Bucket n) :=
    slotSite k r z.2.1 z.2.2 ((Event.path k (a z.1)).site 11)
  have h := unionCost (fun a => pins j k a r v) (fun _ => False) B W nn (by
    intro a p
    have paid : W a = 1 := by
      have u := ((admission k j r a v).mp p).2
      have g := (serves_iff k r a).mpr p.1.1.1.2
      unfold W booked Masks.ind
      rw [if_pos (And.intro u g)]
    obtain ⟨i,c,b,u⟩ := slotCover (by omega : 10 < j) p.1.1
    exact ⟨paid,Or.inr ⟨(i,c,b),u⟩⟩)
  simp only [if_false,sum_const_zero,zero_add] at h
  let m := min 22 (j+1)
  let rate (i : Fin n) := cost 22 + if i ∈ named v then cost m else 0
  have term (z : Fin n × Bool × Bool) :
      (∑ a, if B z a then W a else 0) ≤ rate z.1 * ∑ a,W a := by
    by_cases yes : z.1 ∈ named v
    · refine le_trans (single (k:=k) (r:=r) z.1 z.2.1 z.2.2 (by dsimp [m];omega : 15 ≤ m)
        (min_le_left _ _) nn (fun a => invariant top (min_le_left _ _) v a z.1 (fun _ => min_le_right _ _))) ?_
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun a _ => nn a))
      simp only [rate,if_pos yes]
      exact le_add_of_nonneg_left (by unfold cost; positivity)
    simp only [rate,if_neg yes,add_zero]
    exact single (k:=k) (r:=r) z.1 z.2.1 z.2.2 (by decide) le_rfl nn
      (fun a => invariant top le_rfl v a z.1 (fun u => (yes u).elim))
  unfold avg
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine h.trans ((sum_le_sum fun z _ => term z).trans_eq ?_)
  rw [←sum_mul]
  have card : (named v).card = 3 := by
    rw [named,card_image_of_injective _ v.2.injective,card_univ,Fintype.card_fin]
  have eq : (∑ z : Fin n × Bool × Bool, rate z.1) = price j n := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
    rw [←mul_sum]
    unfold rate
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←sum_filter,
        filter_mem_eq_inter,univ_inter,sum_const,card,nsmul_eq_mul]
    norm_num [price,m]
  rw [eq]
end
noncomputable section
open Finset Contacts Batch Paths Returns Tensor
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

theorem bound {n : ℕ} (k : Fin 3) (j : ℕ) (v : Names n) (hj : j ≤ 27) (hn : n ≤ 28) :
    pinCost j k v ≤ Load.unitCap k * (Returns.coarse j k v.1 * reduction j n) *
      (2050/2048)^3 * guardOnly n := by
  have b (r : Ticket) : (avg fun a => Masks.ind (pins j k a r v)) ≤
      (reduction j n * guardFactor k j v.1) * avg (fun a => Masks.ind (guardEvent k n a r)) := by
    unfold reduction
    split
    · rename_i h
      rw [mul_assoc]
      exact (Later.pinMean h hn r v).trans (mul_le_mul_of_nonneg_left (bookedBound k j r v hj)
        (by positivity))
    rename_i h
    rw [mul_assoc]
    exact (mean (by omega) hj r v).trans (mul_le_mul_of_nonneg_left
      (bookedBound k j r v hj) (by unfold price cost; positivity))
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

theorem checked : totalOrdered * 10^6 ≤ 29480967718496930093587635404 :=
  (mul_le_mul_of_nonneg_right billBound (by norm_num : (0:ℚ) ≤ 10^6)).trans numeric
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Prefix
