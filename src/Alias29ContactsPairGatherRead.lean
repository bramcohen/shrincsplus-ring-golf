import Alias29ContactsPairVacantEval
import Alias29ContactsPairGatherEval
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 11100

theorem polyBound (L R : ℕ) (f : ℕ → ℕ) (h : ∀ k,k<L → f k<R) :
    poly L R f < R^L := by
  induction L with
  | zero => simp [poly]
  | succ L ih =>
    unfold poly
    rw [sum_range_succ,pow_succ]
    have y := ih (fun j hj => h j (by omega))
    have z := Nat.mul_le_mul_right (R^L) (h L (by omega))
    rw [Nat.succ_mul,mul_comm R] at z
    unfold poly at y
    omega

theorem polyDigits (L R : ℕ) (f : ℕ → ℕ) (h : poly L 1 f<R) :
    poly L R f < R^L := by
  apply polyBound
  intro i hi
  simp only [poly,one_pow,mul_one] at h
  exact lt_of_le_of_lt (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)) h

variable (u b e l R T L : ℕ) (i out : Bool) (tag : Fin 3)
theorem matrixEq :
    PairLite.matrix u b e l R T L i out tag.val =
      poly (L+1) T (fun k => channelEval u b k (lanes e l) false i out tag R) := by
  let F := fun k m d => lineItem m (natCode u b k (lanes e l) m false d R)
    (natCode u b k (lanes e l) m true d R) tag
  let V := fun k => ∑ w : Mask, if pending w=out then F k (needMask i w) w else 0
  change _ = poly _ _ V
  simp only [V,splitPending]
  simp only [PairLite.matrix,quoteEq,poly,trio,F,add_mul,sum_add_distrib]
  rfl

theorem matrixRead (k : ℕ) (hk : k≤L) (p : 1≤R) (t : R^(L+e+l+1)≤T)
    (h : ∀ j,j≤L → channelEval u b j (lanes e l) false i out tag 1<R) :
    unpack T (PairLite.matrix u b e l R T L i out tag.val) k =
      channelEval u b k (lanes e l) false i out tag R := by
  rw [matrixEq]
  refine extract T ((show 0<R^(L+e+l+1) by positivity).trans_le t) (L+1) _ ?_ k (by omega)
  intro j hj
  have y := h j (Nat.le_of_lt_succ hj)
  rw [←channelPoly] at y ⊢
  have z := polyDigits _ _ _ y
  apply z.trans_le
  exact (Nat.pow_le_pow_right p (by simp only [populationSize,lanes,if_true,Bool.false_eq_true,if_false]; omega)).trans t
#print axioms matrixRead
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
