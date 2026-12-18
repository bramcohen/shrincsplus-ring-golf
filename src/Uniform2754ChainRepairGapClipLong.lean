import Uniform2754ChainRepairGapClipAdvance
import Uniform2754ChainRepairGapClipStripe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Single
variable {n u b : ℕ} {g : Fin n → Status} {p : Pick (Fin n)} {w : Window}

theorem extraLong (h : weight g u b p ≠ 0) (r : Describes b g w)
    (i j : Bool) {F : Scalar} {D : ℚ}
    (v : ∀ i j w,0 ≤ F i j w) (uV : ∀ i j w,F i j w ≤ D)
    (lo : 0<load p false+load p true) (hi : load p false+load p true ≤ 73) :
    avg (fun x => wholeRow u b n w i j F x (load p)) ≤ 16^(load p false + load p true) * D := by
  have pos := (v i j w).trans (uV i j w)
  rw [mul_comm (16^_),←avgConst (A:=Bits 4) (D * 16^(load p false + load p true))]
  apply avgMono
  intro f
  have cost :
      (∑ d : Mask,D*((slotMass (load p false) (load p true) (needMask i d):ℚ)/4)) ≤
        D*16^(load p false+load p true) := by
    rw [←mul_sum,←sum_div,←Nat.cast_sum]
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (by norm_num : (0:ℚ)<4)).mpr ?_) pos
    rw [mul_comm]
    exact_mod_cast grant _ _ i lo hi
  refine le_trans (sum_le_sum ?_) cost
  intro d _
  let m := needMask i d
  let V := fun s => F (pending d) (paid j d) (projectedWindow w n (w.k+load p false+load p true) s m)
  have e := wholeRead (m:=m) (f:=stencil b f) d V r h
  rw [Fintype.card_fin] at e
  change readPrice _ _ (matrixPower _ _ _ _ _ m _ _ _) V / discount m / _ ≤ _
  rw [←e]
  exact (onePanel d (V:=V) (fun _ => v ..) (fun _ => uV ..) h r.reach.1).trans
    (mul_le_mul_of_nonneg_left (tallyBound (by decide) _) pos)
#print axioms extraLong
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
