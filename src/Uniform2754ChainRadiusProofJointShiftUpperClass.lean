import Uniform2754ChainRadiusProofJointShiftBroadKernel
import Uniform2754ChainRadiusProofJointShiftOtherGuards
import Uniform2754ChainRadiusProofJointShiftClassGuard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.Radix RapidRank
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option exponentiation.threshold 23000

theorem wideLimit (u b d : ℕ) (h : PairLite.fullCheck u b d = true)
    (k e l : ℕ) (hp : k+e+l≤28) (hd : e+l≤d) (i : Bool) :
    PairLite.limit u b k e l i < 2^768 := by
  unfold PairLite.fullCheck at h
  have t := upOk (upOk (upOk h (by omega : k≤28))
    (by omega : e ≤ min d (28-k))) (by omega : l ≤ min d (28-k)-e)
  simp only [decide_eq_true_eq] at t
  cases i;exact t.2;exact t.1

theorem wideReady (a : Fin 6) (ha : a.val < 5) :
    PairLite.fullCheck (widthAt a) (blockAt a) 28 = true := by
  fin_cases a
  · exact PairLite.full00
  · exact PairLite.full10
  · exact PairLite.full20
  · exact PairLite.full30
  · exact PairLite.full40
  · exact False.elim ((by decide : ¬((5:Fin 6).val<5)) ha)


section
variable (u b k e l : ℕ) (i seen out : Bool) (tag : Fin 4)
theorem upperLimit :
    upperEval u b k (lanes e l) i seen out tag 1 ≤ PairLite.limit u b k e l i := by
  let n := lanes e l
  let G := fun m (_ : Mask) => 8*(freeCode u b k n m false 1+freeCode u b k n m true 1)
  apply le_trans (b:=∑ d : Mask, if pending d=out then G (needMask i d) d else 0)
  · simp only [upperEval,ite_and]
    apply sum_le_sum
    intro d _
    split
    · split
      · exact modeUpper (needMask i d) _ _ tag
      exact Nat.zero_le _
    exact le_rfl
  apply le_of_eq
  rw [splitPending]
  have f (p q s t : Bool) : (fun j : Fin 4 =>
      if j.val=0 then p else if j.val=1 then q else if j.val=2 then s else t) =
      (![p,q,s,t]:Masks.Mask) := by funext j;fin_cases j <;> rfl
  have g (v : Bool) (m : Masks.Mask) :
      freeCode u b k n (fromBits m) v 1 = PairLite.freeAt u b k n v 1 m := by
    simpa only [fromBits,Equiv.apply_symm_apply] using (freeAtEq u b k n v 1 (fromBits m)).symm
  simp only [G,g,PairLite.limit,trio,f]
  rfl


end

theorem freeShare {u b x y : ℕ} (h : SameAxes u b x y) (k : ℕ) (n : Bool → ℕ)
    (m : Mask) (v : Bool) (R : ℕ) :
    freeCode u b k n m v R = freeCode x y k n m v R := by
  rw [←natTotal,←natTotal]
  exact sum_congr rfl fun d _ => natCongr h k n v R m d

theorem upperRead (u b k e l s : ℕ) (hb : b ≤ 7) (hp : k+e+l ≤ 28)
    (hs : s ≤ k+e+l) (i seen out : Bool) (tag : Fin 4) :
    unpack (2^768) (unpack (2^22272)
      (broadMatrix (widthAt (kindAt u b)) (blockAt (kindAt u b))
        e l (2^768) (2^22272) (28-e-l) i seen out tag.val) k) s =
      upperWord u b k (lanes e l) i seen out tag s := by
  have ha : (kindAt u b).val < 5 := by
    unfold kindAt
    split_ifs <;> first | decide | omega
  let g (r x : ℕ) := upperEval u b x (lanes e l) i seen out tag r
  have p (x : ℕ) (hx : x≤28-e-l) : g 1 x < 2^768 := by
    simp only [g,upperEval,freeShare (RapidRank.chosen u b)]
    exact lt_of_le_of_lt (upperLimit (widthAt (kindAt u b)) (blockAt (kindAt u b)) x e l i seen out tag)
      (wideLimit _ _ _ (wideReady _ ha) x e l (by omega) (by omega) i)
  rw [broadMatrixEq]
  have eq (r x : ℕ) : upperEval (widthAt (kindAt u b)) (blockAt (kindAt u b))
      x (lanes e l) i seen out tag r = g r x := by
    simp only [g,upperEval,freeShare (RapidRank.chosen u b)]
  simp only [eq]
  have y : unpack (2^22272) (poly (28-e-l+1) (2^22272) (g (2^768))) k = g (2^768) k := by
    refine extract _ (by positivity) _ _ ?_ _ (by omega)
    intro x hx
    have hh := p x (by omega)
    unfold g at hh ⊢
    rw [←upperPoly] at hh ⊢
    refine (polyDigits _ _ _ hh).trans_le ?_
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by simp [populationSize,lanes];omega)
  rw [y]
  have z := p k (by omega)
  unfold g at z ⊢
  rw [←upperPoly] at z ⊢
  exact polyExtract z (by simp [populationSize,lanes];omega)
#print axioms upperRead
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
