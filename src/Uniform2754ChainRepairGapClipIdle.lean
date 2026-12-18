import Uniform2754ChainRepairGapClipStill
import Uniform2754ChainRepairGapClipUnion
import Uniform2754ChainRepairGapClipLong
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Single
variable {n u b : ℕ} {g : Fin n → Status} {p : Pick (Fin n)} {w : Window}

theorem zeroLong (h : weight g u b p ≠ 0) (r : Describes b g w)
    (i j : Bool) {F : Scalar} {D : ℚ}
    (v : ∀ i j w,0 ≤ F i j w) (uV : ∀ i j w,F i j w ≤ D)
    (lo : load p false + load p true = 0) :
    avg (fun x => wholeRow u b n w i j F x (load p)) ≤ D := by
  have pos := (v i j w).trans (uV i j w)
  refine le_trans ?_ (avgConst (A:=Bits 4) D).le
  apply avgMono
  intro f
  let s := stencil b f
  let V := fun d z => F (pending d) (paid j d)
    (projectedWindow w n (w.k+load p false+load p true) z (needMask i d))
  have total := allPanel (V:=V) (m:=∅) (f:=s) (fun _ _ => v ..) (fun _ _ => uV ..) h r.reach.1
  have h0 := show load p false=0 by omega
  have h1 := show load p true=0 by omega
  have cell (m : Mask) : D * (tallyProduct u b n (atAge b g 0).card (load p) m s 3 (fun _ => 1) / discount m) ≤
      (if m.Nonempty then 0 else D) := by
    refine (mul_le_mul_of_nonneg_left (tallyBound (by decide) _) pos).trans ?_
    rw [h0,h1,emptyBill]
    split <;> norm_num
  refine le_trans ?_ (total.trans ((cell ∅).trans (by simp)))
  rw [sum_div]
  refine sum_le_sum fun d _ => ?_
  let m := needMask i d
  have e := wholeRead (m:=m) (f:=s) d (V d) r h
  rw [Fintype.card_fin] at e
  change readPrice _ _ (matrixPower _ _ _ _ _ m _ _ _) (V d) / discount m / _ ≤ _
  rw [←e]
  by_cases ne : m.Nonempty
  · have z := (onePanel (m:=m) (f:=s) d (V:=V d) (fun _ => v ..) (fun _ => uV ..) h r.reach.1).trans (cell m)
    rw [if_pos ne] at z
    refine z.trans (div_nonneg ?_ (by positivity))
    refine sum_nonneg fun l _ => sum_nonneg fun a _ => sum_nonneg fun z _ => ?_
    dsimp only
    split
    · refine mul_nonneg (prod_nonneg fun j _ => basePos ..) (mul_nonneg ?_ (v ..))
      unfold avg
      exact div_nonneg (sum_nonneg fun _ _ => by unfold Masks.ind;split <;> norm_num) (by positivity)
    exact le_rfl
  rw [not_nonempty_iff_eq_empty.mp ne]
#print axioms zeroLong
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
