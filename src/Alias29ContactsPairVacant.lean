import Alias29ContactsPairPermute
import Alias29ContactsPairChannelEval
import Alias29ContactsPairWideSum
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11600
section
section
section
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
variable (u b k d : ℕ) (m : Mask) (v : Bool) (R : ℕ)
def mixedFree :=
  let t := fun _ : Fin 4 => cap b+1
  let U := booth u b (fun _ => false) .pending (some false) v t R none
  let V := booth u b (fun _ => false) .pending (some true) v t R none
  radix b * (d.descFactorial (2*m.card) * (U+V)^(d-2*m.card)) *
    booth u b (fun _ => false) .centered none v t R none ^ k *
    ∏ i, ∑ x, seat u b m v t R i x

theorem mergedFree :
    (∑ e ∈ range (d+1), d.choose e * freeCode u b k (lanes e (d-e)) m v R) =
      mixedFree u b k d m v R := by
  let h := demand (hue (m:=m)) false
  let a := demand (hue (m:=m)) true
  have y : 2*m.card = h+a := (demandSum m).symm.trans (add_comm a h)
  simp only [freeCode,codeTerm,fees,Fintype.prod_bool,room,lanes,if_true,
    Bool.false_eq_true,if_false,mixedFree,y,←mergePowers,mul_sum,sum_mul]
  apply sum_congr rfl
  intro e _
  unfold h a
  ac_rfl

def mix (d : ℕ) (f : ℕ → ℕ) := ∑ e ∈ range (d+1), d.choose e * f e

theorem mixLine (P T : ℕ → ℕ) (a : Fin 3) (h : ∀ e,e≤d → T e ≤ P e) :
    mix d (fun e => lineItem m (P e) (T e) a) = lineItem m (mix d P) (mix d T) a := by
  unfold mix lineItem
  split_ifs <;> simp only [mul_zero,sum_const_zero,mul_add,sum_add_distrib,
    mul_left_comm _ 8,mul_left_comm _ 4,←mul_sum]
  simp only [Nat.mul_sub]
  rw [←Nat.mul_sub,←sum_tsub_distrib]
  exact fun i hi => Nat.mul_le_mul_left _ (h i (Nat.le_of_lt_succ (mem_range.mp hi)))
#print axioms mergedFree
end

open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
variable (u b k d : ℕ) (i out : Bool) (a : Fin 3) (R : ℕ)
def mixChannel (coarse : Bool) (s : ℕ) :=
  mix d fun e => channel u b k (lanes e (d-e)) coarse i out s a
def mergeEval :=
  ∑ w : Mask, if pending w=out then
    lineItem (needMask i w) (mixedFree u b k d (needMask i w) false R)
      (mixedFree u b k d (needMask i w) true R) a else 0

theorem popSplit (e : ℕ) (he : e≤d) :
    populationSize k (lanes e (d-e)) = k+d := by simp [populationSize,lanes];omega

theorem mixPoly (coarse : Bool) :
    poly (k+d+1) R (mixChannel u b k d i out a coarse) =
      mix d (fun e => channelEval u b k (lanes e (d-e)) coarse i out a R) := by
  simp only [poly,mixChannel,mix,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  rw [←channelPoly,popSplit k d e (Nat.le_of_lt_succ (mem_range.mp he)),poly,mul_sum]
  simp only [mul_assoc]

theorem freeThin (e : ℕ) (m : Mask) :
    freeCode u b k (lanes e (d-e)) m true R ≤
    freeCode u b k (lanes e (d-e)) m false R := by
  let n := lanes e (d-e)
  have y (v : Bool) := polyCoeff u b k n m v ∅ true R
  simp only [evalAt,if_true] at y
  rw [←y,←y]
  exact sum_le_sum fun s hs => Nat.mul_le_mul_right _ (coeffThin _ _ _ _ _ _ _ s (mem_range.mp hs))

theorem mergedPoly :
    poly (k+d+1) R (mixChannel u b k d i out a true) = mergeEval u b k d i out a R := by
  rw [mixPoly]
  simp only [mix,channelEval,evalAt,if_true,mul_sum,mergeEval]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  split
  · rw [←mergedFree,←mergedFree]
    exact mixLine d (needMask i w) _ _ a (fun e _ => freeThin u b k d R e (needMask i w))
  simp

theorem readMerged (s : ℕ) (h : mergeEval u b k d i out a 1<R) (hs : s<k+d+1) :
    unpack R (mergeEval u b k d i out a R) s = mixChannel u b k d i out a true s := by
  rw [←mergedPoly] at h ⊢
  exact polyExtract h hs
#print axioms readMerged
end

open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
abbrev Spread := Bool → Bool → Fin 3 → ℕ → ℕ
def weightedChannels (A : ℕ) (c : Spread) (F : Bool → Fin 3 → ℕ → ℕ) (i : Bool) :=
  ∑ s ∈ range (A+1), ∑ a, ∑ out, c i out a s * F out a s
def bandSpread (u b k d e cut : ℕ) : Spread :=
  fun i out a s => channel u b k (lanes e (d-e)) (decide (cut≤k+d)) i out s a
def allSpread (u b k d cut : ℕ) : Spread :=
  fun i out a => mixChannel u b k d i out a (decide (cut≤k+d))
def future (q : ℕ) (w : Window) (i j : Bool) (A : ℕ) (B : Bill) :=
  fun out (a : Fin 3) s => B out (markNext i j out a) (advanceWindow w q A s a.val)

theorem bandWeight (u b q : ℕ) (w : Window) (i j : Bool) (B : Bill) (cut d e : ℕ) (he : e≤d) :
    rowsOf u b q w i j (lanes e (d-e)) B (decide (cut≤w.k+d)) =
      weightedChannels (w.k+d) (bandSpread u b w.k d e cut) (future q w i j (w.k+d) B) i := by
  rw [rowsOf,popSplit w.k d e he]
  rfl

theorem allWeight (u b q k : ℕ) (i j : Bool) (B : ℕ → Bill) (cut d : ℕ) :
    mixedHead u b q k i j B cut d =
      weightedChannels (k+d) (allSpread u b k d cut) (future q (origin k) i j (k+d) (B d)) i := by
  rw [mixedHead]
  apply Eq.trans (b:= ∑ e ∈ range (d+1), d.choose e *
    weightedChannels (k+d) (bandSpread u b k d e cut) (future q (origin k) i j (k+d) (B d)) i)
  · apply sum_congr rfl
    intro e he
    exact congrArg (d.choose e * ·) (bandWeight u b q (origin k) i j (B d) cut d e
      (Nat.le_of_lt_succ (mem_range.mp he)))
  simp only [weightedChannels,allSpread,mixChannel,mix,bandSpread,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
#print axioms allWeight
end

open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
variable (u b : ℕ) (f : Fin 4 → Bool) (g : Status) (p : Option Bool)
  (v : Bool) (R : ℕ)

theorem fullCount (r : Choice) : oneCount b r (fun _ => cap b+1) = radix b := by
  have z := countValue b (fun _ => cap b+1) r (fun _ => le_rfl)
  simp only [Masks.ind,offerBound,if_true,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at z
  exact_mod_cast z

def openBooth (l : Role) :=
  ((offers g u b f l).map (fun r => rawNum g p v r * stayNum r R)).sum

theorem vacantBooth (l : Role) :
    booth u b f g p v (fun _ => cap b+1) R l =
      radix b * openBooth u b f g p v R l := by
  unfold booth openBooth
  generalize offers g u b f l = L
  induction L with
  | nil => simp
  | cons r t ih =>
    simp only [List.map_cons,List.sum_cons,ih,sliceNum,fullCount]
    ring

variable (m : Mask)
def openSeat (i : Fin 4) (x : Bool) := if i∈m then
  ∏ o : Bool, openBooth u b (stencil b (fun _ => x)) .pending (some (side i)) v R (some (i,o))
  else 1

theorem vacantPair :
    (∏ i, ∑ x, seat u b m v (fun _ => cap b+1) R i x) =
    radix b^(2*m.card) * ∏ i, ∑ x, openSeat u b v R m i x := by
  have z (i : Fin 4) (x : Bool) :
      seat u b m v (fun _ => cap b+1) R i x =
        (if i∈m then (radix b)^2 else 1)*openSeat u b v R m i x := by
    by_cases h : i∈m
    · simp only [seat,openSeat,h,if_true,vacantBooth,prod_mul_distrib,prod_const,card_univ,
        Fintype.card_bool]
    simp [seat,openSeat,h]
  simp only [z,←mul_sum]
  rw [prod_mul_distrib,←prod_filter,filter_mem_eq_inter,univ_inter,prod_const,pow_mul]
#print axioms vacantPair
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
