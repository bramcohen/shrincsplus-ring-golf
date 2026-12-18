import Uniform2754ChainRadiusProofJointShiftPolyMode
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000

variable (u b k : ℕ) (n : Bool → ℕ) (i seen out : Bool) (t : Fin 4)
def upperWord (s : ℕ) :=
  ∑ d : Mask, if pending d = out ∧ paid seen d = true then
    let m := needMask i d
    portion m (fullCoeff u b k n m false s) (fullCoeff u b k n m true s)
      (fun r => if r=t.val then 1 else 0)
    else 0

theorem portionWide (m d : Mask) (F : ℕ → ℕ) (s : ℕ) (hs : s < populationSize k n+1) :
    portion m (unitCoeff u b k n m false d s) (unitCoeff u b k n m true d s) F ≤
    portion m (fullCoeff u b k n m false s) (fullCoeff u b k n m true s) F := by
  have h := unitLe u b k n m true d s hs
  have g : unitCoeff u b k n m false d s - unitCoeff u b k n m true d s ≤
      fullCoeff u b k n m false s - fullCoeff u b k n m true s := by
    rw [coveredFull _ _ _ _ _ _ _ hs,coveredFull _ _ _ _ _ _ _ hs,←sum_tsub_distrib]
    · exact single_le_sum (f := fun x => unitCoeff u b k n m false x s - unitCoeff u b k n m true x s) (fun _ _ => Nat.zero_le _) (mem_univ d)
    exact fun x _ => thinSmaller u b k n m x s hs
  unfold portion
  split
  · exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))
      (Nat.mul_le_mul_right _ g)
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ g))

theorem modeWide (s : ℕ) (hs : s < populationSize k n+1) :
    modeWord u b k n i seen s out t ≤ upperWord u b k n i seen out t s := by
  unfold modeWord upperWord
  refine sum_le_sum fun d _ => ?_
  split
  · exact portionWide u b k n _ _ _ s hs
  exact le_rfl


#print axioms modeWide
theorem fullPoly (m : Mask) (v : Bool) (R : ℕ) :
    poly (populationSize k n+1) R (fullCoeff u b k n m v) = freeCode u b k n m v R := by
  simpa only [poly,coefficient,evalAt,if_true] using polyCoeff u b k n m v ∅ true R

theorem fullThin (m : Mask) (s : ℕ) (hs : s<populationSize k n+1) :
    fullCoeff u b k n m true s ≤ fullCoeff u b k n m false s := by
  rw [coveredFull _ _ _ _ _ _ _ hs,coveredFull _ _ _ _ _ _ _ hs]
  exact sum_le_sum fun d _ => thinSmaller u b k n m d s hs

def upperEval (R : ℕ) :=
  ∑ d : Mask, if pending d = out ∧ paid seen d = true then
    let m := needMask i d
    portion m (freeCode u b k n m false R) (freeCode u b k n m true R)
      (fun r => if r=t.val then 1 else 0)
    else 0

theorem upperPoly (R : ℕ) :
    poly (populationSize k n+1) R (upperWord u b k n i seen out t) =
      upperEval u b k n i seen out t R := by
  simp only [upperWord,poly,upperEval,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  split
  · exact (portionPoly _ _ _ _ _ _ (fullThin u b k n (needMask i d))).trans
      (by rw [fullPoly,fullPoly])
  simp
#print axioms upperPoly
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
