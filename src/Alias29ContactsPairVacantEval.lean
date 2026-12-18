import Alias29ContactsPairVacantScale
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 10500

theorem lineScale (m : Mask) (a : Fin 3) (L P T : ℕ) :
    lineItem m (L*P) (L*T) a = L*lineItem m P T a := by
  unfold lineItem
  split_ifs <;> try rw [←Nat.mul_sub]
  all_goals ring

variable (u b k d e : ℕ) (wide i out : Bool) (a : Fin 3) (R : ℕ)
def vacantEval :=
  let amount := fun m v => if wide then openMix u b k m v R d
    else openLocal u b k (lanes e (d-e)) m v R
  ∑ w : Mask, if pending w=out then
    lineItem (needMask i w) (amount (needMask i w) false) (amount (needMask i w) true) a
    else 0

def estimate (cut : ℕ) : Spread :=
  if wide then allSpread u b k d cut else bandSpread u b k d e cut

theorem vacantPoly (cut : ℕ) (h : cut≤k+d) (he : e≤d) :
    poly (k+d+1) R (estimate u b k d e wide cut i out a) =
      (radix b)^(k+d+1)*vacantEval u b k d e wide i out a R := by
  cases wide
  · simp only [estimate,Bool.false_eq_true,if_false]
    unfold bandSpread
    simp only [decide_eq_true h]
    conv_lhs => rw [←popSplit k d e he,channelPoly]
    simp only [channelEval,vacantEval,evalAt,if_true,vacantLocal,popSplit k d e he,
      lineScale,mul_sum,mul_ite,mul_zero,Bool.false_eq_true,if_false]
  simp only [estimate,if_true,allSpread,decide_eq_true h,mergedPoly]
  simp only [mergeEval,vacantEval,vacantMixed,lineScale,mul_sum,mul_ite,mul_zero,if_true]

theorem vacantRead (cut s : ℕ) (h : cut≤k+d) (he : e≤d) (hs : s≤k+d)
    (ok : (radix b)^(k+d+1)*vacantEval u b k d e wide i out a 1<R) :
    unpack R ((radix b)^(k+d+1)*vacantEval u b k d e wide i out a R) s =
      estimate u b k d e wide cut i out a s := by
  rw [←vacantPoly _ _ _ _ _ _ _ _ _ _ _ h he] at ok ⊢
  exact polyExtract ok (Nat.lt_succ_of_le hs)
#print axioms vacantRead
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
