import Uniform2754OutsideTripleInteriorEarly
import Uniform2754OutsideTripleInteriorLate
import Uniform2754OutsideTripleInteriorNumber
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Tensor
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 25000

def band (lo hi : ℕ) (j : Fin 44) (q : ℚ) :=
  if lo ≤ j.val ∧ j.val ≤ hi then q else 0

def slotCost (j : Fin 44) (n : ℕ) :=
  band 1 5 j (firstFraction n * plain n) + band 6 20 j (plain n) +
  band 21 23 j (lastFraction n * plain n) + band 24 27 j (lastFraction n * grouped n)

private theorem sumBand (lo hi c : ℕ)
    (h : (univ.filter (fun j : Fin 44 => lo ≤ j.val ∧ j.val ≤ hi)).card = c)
    (q : ℚ) : ∑ j,band lo hi j q = c*q := by
  unfold band
  rw [←sum_filter,sum_const,nsmul_eq_mul,h]

theorem sumSlot (n : ℕ) : ∑ j,slotCost j n = combined n := by
  unfold slotCost combined
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sumBand 1 5 5 (by decide +kernel),sumBand 6 20 15 (by decide +kernel),
    sumBand 21 23 3 (by decide +kernel),sumBand 24 27 4 (by decide +kernel)]
  push_cast
  ring

theorem slotNN (j : Fin 44) (n : ℕ) : 0 ≤ slotCost j n := by
  have x : 0 ≤ plain n := by
    unfold plain quote slope
    exact sum_nonneg fun _ _ =>
      ite_nonneg (mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ => by positivity)) le_rfl
  have y : 0 ≤ grouped n := by
    unfold grouped quote slope
    exact sum_nonneg fun _ _ =>
      ite_nonneg (mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ => by positivity)) le_rfl
  unfold slotCost band firstFraction lastFraction
  exact add_nonneg (add_nonneg (add_nonneg (ite_nonneg (by positivity) le_rfl)
    (ite_nonneg x le_rfl)) (ite_nonneg (by positivity) le_rfl)) (ite_nonneg (by positivity) le_rfl)

theorem actualMean (j : Fin 44) (hj : inRange j) (k : Fin 3) (n : ℕ) (hn : n ≤ 28)
    (r : Ticket) :
    (avg fun a => Masks.ind (rest j.val k n a r)) ≤
      slotCost j n * avg (fun a => Masks.ind (guardEvent k n a r)) := by
  unfold inRange at hj
  by_cases h : j.val ≤ 23
  · have g := guarded (k:=k) (r:=r) h hn
    rw [plain_eq] at g
    by_cases u : j.val ≤ 5
    · have e : slotCost j n = firstFraction n * plain n := by
        simp [slotCost,band,hj.1,u,show ¬6 ≤ j.val by omega,
          show ¬21 ≤ j.val by omega,show ¬24 ≤ j.val by omega]
      rw [e,mul_assoc]
      exact (early u hn r).trans (mul_le_mul_of_nonneg_left g (by positivity))
    by_cases v : j.val ≤ 20
    · have e : slotCost j n = plain n := by
        simp [slotCost,band,u,v,show 6 ≤ j.val by omega,show ¬21 ≤ j.val by omega,
          show ¬24 ≤ j.val by omega]
      rw [e]
      apply le_trans _ g
      apply avgMono
      intro a
      by_cases hit : rest j.val k n a r
      · rw [paid hit]
        exact (if_pos hit).le
      rw [Masks.ind,if_neg hit]
      exact markedNN _
    have e : slotCost j n = lastFraction n * plain n := by
      simp [slotCost,band,u,v,h,show 21 ≤ j.val by omega,show ¬24 ≤ j.val by omega]
    rw [e,mul_assoc]
    exact (late (by omega) hj.2).trans
      (mul_le_mul_of_nonneg_left g (by positivity))
  have g := InteriorFuture.lateGuard (k:=k) (r:=r) (by omega) hj.2 hn
  rw [grouped_eq] at g
  have e : slotCost j n = lastFraction n * grouped n := by
    simp [slotCost,band,h,hj.2,show 24 ≤ j.val by omega,show ¬j.val ≤ 20 by omega,
      show ¬j.val ≤ 5 by omega]
  rw [e,mul_assoc]
  exact (late (by omega) hj.2).trans
    (mul_le_mul_of_nonneg_left g (by positivity))

def raw (j : Fin 44) : Rates := fun k i =>
  slotCost j (i.val+1) * (Load.unitCap k * guardOnly (i.val+1))

theorem layer (j : Fin 44) (hj : inRange j) (k : Fin 3) (n : ℕ) (hn : n ≤ 28) :
    occurrenceCost (rest j.val) k n ≤ slotCost j n * (Load.unitCap k * guardOnly n) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (pureGuard k n) (slotNN _ _))
  rw [occurrenceCost,occurrenceCost,avgTimes,avgTimes (Load.unitCap k)
    (fun a => avg (fun r => Masks.ind (guardEvent k n a r))),
    mul_left_comm (slotCost j n),Paired.swapAvg,Paired.swapAvg
      (fun a r => Masks.ind (guardEvent k n a r)),←avgTimes (slotCost j n)]
  exact mul_le_mul_of_nonneg_left (avgMono (actualMean j hj k n hn)) (Load.capPos _)

theorem row (j : Fin 44) : tableCost (residual j) ≤ tableCost (raw j) + tableCost (edgeRow j) := by
  rw [←tablePlus]
  apply tableMono
  intro k i
  have pos : 0 ≤ raw j k i := mul_nonneg (slotNN _ _)
    (mul_nonneg (Load.capPos _) (by unfold guardOnly; positivity))
  by_cases inside : inRange j
  · have no : ¬edge j := by unfold inRange at inside; unfold edge;omega
    simp only [residual,edgeRow,no,false_and,if_false,if_pos inside,add_zero]
    split
    · exact pos
    exact layer j inside k _ (by omega)
  have edgeIff : edge j ↔ ¬covers j := by
    unfold edge covers; unfold inRange at inside;omega
  apply le_add_of_nonneg_of_le pos
  by_cases small : i.val+1 ≤ 2
  · simp [residual,edgeRow,small,show ¬3 ≤ i.val+1 by omega]
  simp [residual,edgeRow,remaining,inside,small,edgeIff,show 3 ≤ i.val+1 by omega]

theorem actual : totalResidual ≤ tableCost priceRow + outsideEdge := by
  have eq : ∑ j,tableCost (raw j) = tableCost priceRow := by
    unfold tableCost raw priceRow
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [←mul_sum,←sum_mul,sumSlot]
  unfold totalResidual outsideEdge
  rw [←eq,←sum_add_distrib]
  exact sum_le_sum fun j _ => row j

theorem checked : totalResidual ≤ physicalCeiling / 10^6 + outsideEdge :=
  actual.trans (add_le_add_left ((le_div_iff₀ (by norm_num : (0:ℚ) < 10^6)).mpr physicalNumeric) _)

#print axioms checked
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
