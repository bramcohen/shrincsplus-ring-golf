import Alias29EdgeFuture
import Alias29DotRows
import Alias29MixRows
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
theorem weightedLimitRow {u q b t i h : ℕ} {z : Count} (e : SlotBound u q b z t i h)
    (d : Convolve.Kernel) (r g : ℕ) (hi : i≠0) :
    (∑ j : Fin 12, (d j:ℚ)*price u q (b+1) (z.next q t i h) (laneIndex z.k r g t i j.val)) ≤
    dyad (Integer.weightedRow d (slotWord u q b z t i h) (t-z.k-g) r) := by
  let v := slotWord u q b z t i h
  have a : ∀ j : Fin 12, laneIndex z.k r g t i j.val ≤ 65 := by
    intro j; unfold laneIndex Lanes.nextLane;split <;> omega
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (e.limit _ (a j)) (Nat.cast_nonneg (d j))).trans (le_of_eq ?_)
  by_cases hr : r=0
  · simp only [Integer.weightedRow,laneIndex,hr,true_or,if_true,Radix.unpack]
    rw [dyadMul,Nat.cast_sum,sum_mul]
  simp only [Integer.weightedRow,laneIndex,hi,hr,or_self,if_false,Convolve.dot,dyad,Nat.cast_sum,
    Nat.cast_mul,sum_div,mul_div_assoc]
theorem zeroPiece {b s q r a c : ℕ} {z : Count} (F : Next)
    (hs : Integer.legalSlot (Integer.shape b) s) (hb : Integer.blocked s a c=false)
    (hk : z.k≠0) (ht : z.k+a+c≤6) :
    piece b s q r z.k a c z (action q b z) F 0 = flatTerm b s q z.k a c z F 0 := by
  have e := actionValid q b z (z.k+a+c) 0 (Or.inr (Or.inr rfl))
  simp only [piece,flatTerm,laneIndex,or_true,if_true,e,Bool.false_eq_true,if_false,div_one,
    Integer.scalar,if_neg (show ¬z.k+a+c≥7 by omega),if_neg hk,gainMass _ _ _ _ _ _ hs hb hk ht (Nat.zero_le _),
    sum_add_distrib,←sum_mul,Nat.cast_add,Nat.cast_sum,add_mul]
#print axioms weightedLimitRow
#print axioms zeroPiece
end
end Short2755.Primary.RootGame.Alias29.Reentry
