import Uniform2754OutsideTripleTensorPoint
import Uniform2754OutsideTripleHistoricalGuard
import Uniform2754OutsideTripleHistoricalGuardPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
noncomputable section
open Finset Contacts PhysicalRanks Batch Paths Returns
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
variable {n : ℕ} (k : Fin 3) (j : ℕ) (r : Ticket) (v : Names n) (a : Bucket n)

def time (j : ℕ) (s : Fin 3) : Fin 3 → ℕ := ![j+1+far s,j+1+1,j+1+near s]
def req (s : Fin 3) : Fin 3 → Site → Prop :=
  ![(fun x => (firstFrame k r j).atSite (far s) x 1024),
    (fun x => (firstFrame k r j).atSite 1 x 1025),
    (fun x => (firstFrame k r j).atSite (near s) x (1024+size (near s)))]

theorem placed (h : pins j k a r v) :
    ∀ i,req k j r v.1 i ((Event.path k (a (v.2 i))).site (time j v.1 i)) := by
  have e := h.2
  intro i
  fin_cases i
  · exact e.1.2.2
  · exact e.2.1.2.2
  exact e.2.2.2.2

def guardFactor (s : Fin 3) := Returns.coarse j k s * (2050 / 2048)^3
theorem groupBound (hj : j ≤ 27) :
    (avg fun a => Masks.ind (pins j k a r v)) ≤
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
  by_cases h : pins j k x r v
  · have u : guardEvent k n x r := h.1.1.1.2
    have b := placed k j r v x h
    simp [Masks.ind,h,u,b]
  simp only [Masks.ind,if_neg h]
  split <;> split <;> norm_num
end
noncomputable section
open Finset Contacts Batch Paths Returns
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000

theorem pinBound {n : ℕ} (k : Fin 3) (j : ℕ) (v : Names n) (hj : j ≤ 27) :
    pinCost j k v ≤ Load.unitCap k * Returns.coarse j k v.1 * (2050/2048)^3 * guardOnly n := by
  have b (r : Ticket) : (avg fun a => Masks.ind (pins j k a r v)) ≤
      guardFactor k j v.1 * avg (fun a => Masks.ind (guardEvent k n a r)) := by
    exact groupBound k j r v hj
  have h : pinCost j k v ≤ guardFactor k j v.1 * occurrenceCost guardEvent k n := by
    rw [pinCost,occurrenceCost,avgTimes,avgTimes (Load.unitCap k)
      (fun a => avg (fun r => Masks.ind (guardEvent k n a r))),
      mul_left_comm (guardFactor k j v.1),Paired.swapAvg,Paired.swapAvg
        (fun a r => Masks.ind (guardEvent k n a r)),←avgTimes (guardFactor k j v.1)]
    exact mul_le_mul_of_nonneg_left (avgMono b) (Load.capPos _)
  have nn : 0 ≤ guardFactor k j v.1 := by unfold guardFactor Returns.coarse marginal; positivity
  refine h.trans ((mul_le_mul_of_nonneg_left (pureGuard k n) nn).trans_eq ?_)
  unfold guardFactor
  ring

def row (j : Fin 44) : Rates := fun k i => pointRate j k i * (2050/2048)^3 * guardOnly (i.val+1)

theorem rowBound (j : Fin 44) : tableCost (ordered j) ≤ tableCost (row j) := by
  apply tableMono
  intro k i
  by_cases h : 3 ≤ i.val+1
  · by_cases t : inRange j
    · have tt : 1 ≤ j.val ∧ j.val ≤ 27 := t
      simp only [ordered,row,pointRate,pointCap,dif_pos h,if_pos t,if_pos tt]
      rw [mul_assoc ((_:ℕ):ℚ),mul_assoc ((_:ℕ):ℚ)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [mul_sum,sum_mul,sum_mul]
      apply sum_le_sum
      intro s _
      split
      · exact pinBound _ _ _ t.2
      rename_i bad
      have no (a : Bucket (i.val+1)) (r : Ticket) :
          ¬pins j.val k a r (s,firstThree h) :=
        fun e => bad ⟨originAge e.2.1,originAge e.2.2.2⟩
      simp [pinCost,no,Masks.ind,avgConst]
    have tt : ¬(1 ≤ j.val ∧ j.val ≤ 27) := t
    simp only [ordered,row,pointRate,pointCap,if_neg t,dif_pos h,if_neg tt,mul_zero,zero_mul,le_refl]
  simp only [ordered,row,pointRate,dif_neg h,Nat.descFactorial_of_lt (by omega : i.val+1<3),
    Nat.cast_zero,zero_mul,le_refl]

theorem totalBound : totalOrdered ≤ tableCost pointGuardTotal := by
  apply (sum_le_sum (s := univ) fun j _ => rowBound j).trans_eq
  unfold tableCost row pointRate pointGuardTotal pointTotal
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_sum,sum_mul,mul_sum]

theorem checked : totalOrdered * 10^6 ≤ 316236874780696994351416426422 :=
  (mul_le_mul_of_nonneg_right totalBound (by norm_num : (0:ℚ) ≤ 10^6)).trans pointGuardNumeric
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
