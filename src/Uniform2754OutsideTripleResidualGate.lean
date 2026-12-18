import Uniform2754OutsideTripleResidualAge
import Uniform2754OutsideTripleResidualSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def minLoad (k j : ℕ) : ℕ :=
  match k+j with
  | 0 => 29
  | 1 => 28
  | 2 => 16
  | 3 => 8
  | 4 => 4
  | _ => 3

private def checkLoad (k j n : ℕ) :=
  let h := 6-(k+j)
  decide (3 ≤ n → n < minLoad k j →
    Wave.window n (cap n) (46-(j+1+h)) (2^h) < 2^h)

private theorem checkedLoad : (List.range 3).all (fun k => (List.range 5).all
    (fun j => (List.range 29).all (checkLoad k j))) = true := by decide +kernel

theorem loadFloor {k : Fin 3} {n j : ℕ} {a : Bucket n} {r : Ticket}
    (e : deepAt j k n a r) (hi : n ≤ 28) : minLoad k.val j ≤ n := by
  have lo := needTriple k a r e
  by_contra bad
  have low : k.val+j < 5 := by
    by_contra b
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 5 ≤ k.val+j by omega)
    have eq : minLoad k.val j = 3 := by
      unfold minLoad
      rw [hd,Nat.add_comm 5]
      rfl
    omega
  have q := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checkedLoad
    k.val (List.mem_range.mpr k.isLt)) j (List.mem_range.mpr (by omega))) n
    (List.mem_range.mpr (by omega))
  exact earlyNoDeep (h:=6-(k.val+j)) hi (by omega)
    (of_decide_eq_true q lo (by omega)) e

theorem floorZero {k : Fin 3} {n j : ℕ} (hi : n ≤ 28) (h : n < minLoad k.val j) :
    occurrenceCost (deepAt j) k n = 0 := by
  have no (a : Bucket n) (r : Ticket) : ¬deepAt j k n a r :=
    fun e => (not_le.mpr h) (loadFloor e hi)
  simp [occurrenceCost,Masks.ind,no,avgConst]

theorem floorCut {k : Fin 3} {i : Fin 28} {j : Fin 44}
    (h : i.val+1 < minLoad k.val j.val) :
    residual j k i = 0 ∧ physicalThree j k i = 0 := by
  have no (a : Bucket (i.val+1)) (r : Ticket) : ¬deepAt j.val k (i.val+1) a r :=
    fun e => (not_le.mpr h) (loadFloor e i.isLt)
  have absent (a : Bucket (i.val+1)) (r : Ticket) : ¬shape j.val 3 k (i.val+1) a r :=
    fun e => no a r e.1.1
  simp [residual,physicalThree,remaining,rest,occurrenceCost,Masks.ind,no,absent,avgConst]

theorem shapeCut {k : Fin 3} {n j m : ℕ} (h : k.val+j+m < 8) :
    occurrenceCost (shape j m) k n = 0 := by
  have no (a : Bucket n) (r : Ticket) : ¬shape j m k n a r :=
    fun e => (not_le.mpr h) (shapeAge e)
  simp [occurrenceCost,Masks.ind,no,avgConst]

theorem firstEdge : tableCost (edgeRow 0) =
    Load.commonPrice 1 27 * occurrenceCost (deepAt 0) 1 28 +
    ∑ i ∈ Ico (15 : Fin 28) 27, Load.commonPrice 2 i * occurrenceCost (deepAt 0) 2 (i.val+1) +
    Load.commonPrice 2 27 * occurrenceCost (deepAt 0) 2 28 := by
  have e (k : Fin 3) (i : Fin 28) :
      edgeRow 0 k i = if minLoad k.val 0 ≤ i.val+1 then
        occurrenceCost (deepAt 0) k (i.val+1) else 0 := by
    simp only [edgeRow, show edge 0 by exact Or.inl rfl, true_and]
    by_cases h : minLoad k.val 0 ≤ i.val+1
    · have q : 3 ≤ minLoad k.val 0 := by fin_cases k <;> decide
      rw [if_pos h,if_pos (q.trans h)]
      rfl
    rw [if_neg h]
    change (if 3 ≤ i.val+1 then occurrenceCost (deepAt 0) k (i.val+1) else 0) = _
    simp [floorZero i.isLt (show i.val+1 < minLoad k.val 0 by omega)]
  unfold tableCost
  rw [Fin.sum_univ_three]
  simp_rw [e,mul_ite,mul_zero,←sum_filter]
  have z : (univ : Finset (Fin 28)).filter (fun i => minLoad (0:Fin 3).val 0 ≤ i.val+1) = ∅ := by decide +kernel
  have o : (univ : Finset (Fin 28)).filter (fun i => minLoad (1:Fin 3).val 0 ≤ i.val+1) = {27} := by decide +kernel
  have t : (univ : Finset (Fin 28)).filter (fun i => minLoad (2:Fin 3).val 0 ≤ i.val+1) =
      insert 27 (Ico (15:Fin 28) 27) := by decide +kernel
  rw [z,o,t,sum_empty,zero_add,sum_singleton,sum_insert (by decide)]
  rw [add_comm (Load.commonPrice 2 27 * _),←add_assoc]
  rfl

#print axioms loadFloor
#print axioms firstEdge
#print axioms floorCut
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
