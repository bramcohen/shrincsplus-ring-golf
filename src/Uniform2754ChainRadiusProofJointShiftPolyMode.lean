import Uniform2754ChainRadiusProofJointShiftTags
import Alias29ContactsPairEval
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

theorem portionPoly (L R : ℕ) (m : Mask) (P T F : ℕ → ℕ)
    (h : ∀ i, i<L → T i ≤ P i) :
    poly L R (fun s => portion m (P s) (T s) F) = portion m (poly L R P) (poly L R T) F := by
  have sub : poly L R P - poly L R T = poly L R (fun s => P s - T s) := by
    simp only [poly,Nat.sub_mul]
    rw [←sum_tsub_distrib]
    exact fun i hi => Nat.mul_le_mul_right _ (h i (mem_range.mp hi))
  unfold portion
  split <;> rw [sub] <;> simp only [poly,add_mul,sum_add_distrib,sum_mul,mul_sum] <;>
    apply congrArg₂ (· + ·) <;> exact sum_congr rfl fun s _ => by ac_rfl

variable (u b k : ℕ) (n : Bool → ℕ) (i j out : Bool) (t : Fin 4)
def modeEval (R : ℕ) :=
  ∑ d : Mask, if pending d = out ∧ paid j d = true then
    let m := needMask i d
    portion m (natCode u b k n m false d R) (natCode u b k n m true d R)
      (fun r => if r=t.val then 1 else 0)
    else 0

theorem modePoly (R : ℕ) :
    poly (populationSize k n+1) R (fun s => modeWord u b k n i j s out t) =
      modeEval u b k n i j out t R := by
  simp only [modeWord,poly,modeEval,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  split
  · exact (portionPoly _ _ _ _ _ _ (thinSmaller u b k n (needMask i d) d)).trans
      (by rw [polyUnit,polyUnit])
  simp

theorem readMode (R s : ℕ) (h : modeEval u b k n i j out t 1<R)
    (hs : s<populationSize k n+1) :
    unpack R (modeEval u b k n i j out t R) s = modeWord u b k n i j s out t := by
  rw [←modePoly] at h ⊢
  exact polyExtract h hs

#print axioms readMode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
