import Alias29ContactsPairVacant
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11000
section
open Contacts Paths Finset
open scoped Classical
variable (u b k : ℕ) (n : Bool → ℕ) (m : Mask) (v : Bool) (R d : ℕ)
def openCommon :=
  openBooth u b (fun _ => false) .centered none v R none ^ k *
    ∏ i, ∑ x, openSeat u b v R m i x
def openBand (s : Bool) :=
  openBooth u b (fun _ => false) .pending (some s) v R none
def openLocal :=
  fees n m * (∏ a, openBand u b v R a ^ room (hue (m:=m)) n a) *
    openCommon u b k m v R
def openMix :=
  d.descFactorial (2*m.card) * (openBand u b v R false+openBand u b v R true)^(d-2*m.card) *
    openCommon u b k m v R

theorem vacantLocal :
    freeCode u b k n m v R = (radix b)^(populationSize k n+1) * openLocal u b k n m v R := by
  by_cases y : fees n m = 0
  · simp only [freeCode,codeTerm,openLocal,y,mul_zero,zero_mul]
  rw [freeCode,codeTerm,vacantPair,←slots k n m y]
  simp only [vacantBooth,openLocal,openBand,openCommon,mul_pow,prod_mul_distrib,
    prod_pow_eq_pow_sum,pow_add,pow_one]
  ring

theorem vacantMixed :
    mixedFree u b k d m v R = (radix b)^(k+d+1) * openMix u b k m v R d := by
  by_cases y : d<2*m.card
  · simp only [mixedFree,openMix,Nat.descFactorial_of_lt y,zero_mul,mul_zero]
  have f : (radix b)^(k+d+1) =
      (radix b)^k * (radix b)^(d-2*m.card) * (radix b)^(2*m.card)*radix b := by
    rw [←pow_add,←pow_add,←pow_succ,show k+(d-2*m.card)+2*m.card+1=k+d+1 by omega]
  simp only [mixedFree,openMix,openBand,openCommon,vacantPair,vacantBooth,←mul_add,mul_pow,f]
  ring
#print axioms vacantLocal
#print axioms vacantMixed
end

open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
section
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

theorem diffNat (u b k : ℕ) (n : Bool → ℕ) (m w : Mask) (s : ℕ)
    (h : s<populationSize k n+1) :
    unitCoeff u b k n m false w s - unitCoeff u b k n m true w s ≤
    fullCoeff u b k n m false s - fullCoeff u b k n m true s := by
  have p := diffLe u b k n m w s h
  rw [sub_le_iff_le_add,←add_sub_right_comm,le_sub_iff_add_le] at p
  have y : unitCoeff u b k n m false w s + fullCoeff u b k n m true s ≤
      fullCoeff u b k n m false s + unitCoeff u b k n m true w s := by exact_mod_cast p
  omega

theorem channelFree (u b k : ℕ) (n : Bool → ℕ) (i out : Bool) (s : ℕ) (a : Fin 3)
    (hs : s<populationSize k n+1) :
    channel u b k n false i out s a ≤ channel u b k n true i out s a := by
  unfold channel
  apply sum_le_sum
  intro w _
  simp only [lineItem,coefficient,if_true,Bool.false_eq_true,if_false]
  split_ifs
  all_goals first
    | exact le_rfl
    | exact Nat.add_le_add (unitLe u b k n (needMask i w) false w s hs)
        (unitLe u b k n (needMask i w) true w s hs)
    | exact Nat.mul_le_mul_left 8 (unitLe u b k n (needMask i w) true w s hs)
    | exact Nat.mul_le_mul_left 4 (diffNat u b k n (needMask i w) w s hs)

variable (u b k d e : ℕ) (wide i out : Bool) (a : Fin 3) (R : ℕ)
def spreadEval (cut : ℕ) :=
  if cut≤k+d then (radix b)^(k+d+1)*vacantEval u b k d e wide i out a R
  else if wide then mix d (fun j => channelEval u b k (lanes j (d-j)) false i out a R)
  else channelEval u b k (lanes e (d-e)) false i out a R

theorem spreadPoly (cut : ℕ) (he : e≤d) :
    poly (k+d+1) R (estimate u b k d e wide cut i out a) =
    spreadEval u b k d e wide i out a R cut := by
  rw [spreadEval]
  split
  · exact vacantPoly _ _ _ _ _ _ _ _ _ _ _ (by assumption) he
  rename_i h
  cases wide
  · simp only [estimate,Bool.false_eq_true,if_false]
    unfold bandSpread
    simp only [decide_eq_false h]
    rw [←popSplit k d e he,channelPoly]
  simp only [estimate,if_true,allSpread,decide_eq_false h,mixPoly]

theorem spreadCost (cut : ℕ) (he : e≤d) :
    spreadEval u b k d e wide i out a 1 cut ≤
      (radix b)^(k+d+1)*vacantEval u b k d e wide i out a 1 := by
  rw [←spreadPoly _ _ _ _ _ _ _ _ _ _ _ he,←vacantPoly _ _ _ _ _ _ _ _ _ _ 0 (Nat.zero_le _) he]
  apply sum_le_sum
  intro s hs
  apply Nat.mul_le_mul_right
  have p (j : ℕ) (hj : j≤d) :
      bandSpread u b k d j cut i out a s ≤ bandSpread u b k d j 0 i out a s := by
    simp only [bandSpread,Nat.zero_le,decide_true]
    cases decide (cut≤k+d)
    · exact channelFree _ _ _ _ _ _ _ _ (by rw [popSplit k d j hj];exact mem_range.mp hs)
    exact le_rfl
  cases wide
  · exact p _ he
  exact sum_le_sum (fun j hj => Nat.mul_le_mul_left _ (p j (Nat.le_of_lt_succ (mem_range.mp hj))))
#print axioms spreadCost
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
