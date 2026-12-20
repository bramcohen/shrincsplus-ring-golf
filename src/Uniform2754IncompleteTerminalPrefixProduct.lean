import Uniform2754IncompleteTerminalHeadFees
import Uniform2754IncompleteTerminalCenterPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
variable {x y : Fin n → Choice}
variable (p : ℕ → ℚ≥0 × ℚ≥0) (U : Finset (Fin n))

def wordBits (b : ℕ) (K V : Finset (Fin n)) (x : Fin n → Choice) :=
  (∏ i ∈ K, bitCost (x i).1) * ∏ i ∈ V, entryCost p U b x i

theorem heads40 (bs : List Bool) (s : Finset (Fin n)) (y : Fin n → Choice) :
    (∏ i ∈ active s y, unitFee p (decide (i ∈ U)) (lastHeads 40 bs y i)) =
      centerPrice (p 0) (prior s y false) U *
        wordBits p U 0 (prior s y false) (added s y false) y := by
  obtain ⟨eq,dis⟩ := activeDecomp s y false
  rw [←eq,prod_union dis,wordBits,←mul_assoc,centerPrice,←prod_mul_distrib]
  congr 1
  · exact prod_congr rfl fun i hi => lastFee p U bs y i (mem_filter.mp hi).2.2
  exact prod_congr rfl fun i _ => runFee p U (le_refl 40) bs y i

theorem heads36 (bs : List Bool) (a : modelsAt k r b s 36 x) (d : modelsAt k r b s 40 y) :
    (∏ i ∈ active s x ∪ added s y false, unitFee p (decide (i ∈ U)) (bothHeads bs x y i)) =
      wordBits p U 0 ∅ (active s x) x *
        wordBits p U 4 (prior s y false) (added s y false) y := by
  rw [prod_union (addedDisjoint a d),wordBits,prod_empty,one_mul,wordBits,←mul_assoc]
  congr 1
  · rw [priorEq a d,liveSet,prod_filter,←prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    rw [bothHeads,if_neg (mem_filter.mp hi).2]
    split
    · exact combinedFee p U bs x y i
    rw [mul_one]
    exact runFee p U (le_refl 36) bs x i
  apply prod_congr rfl
  intro i hi
  have m := (mem_filter.mp (mem_sdiff.mp hi).1).1
  have dark : (x i).1 = .dark := by
    by_contra ne
    exact disjoint_left.mp (addedDisjoint a d) (mem_filter.mpr ⟨m,ne⟩) hi
  rw [bothHeads,if_pos dark]
  exact runFee p U (by decide : 36 ≤ 40) bs y i

#print axioms heads40
#print axioms heads36
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
