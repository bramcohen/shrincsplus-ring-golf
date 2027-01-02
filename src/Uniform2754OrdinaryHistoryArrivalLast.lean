import Uniform2754OrdinaryHistoryArrivalWhole
import Uniform2754OrdinaryHistoryDutyCap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 2200000
set_option maxRecDepth 13000
section
open Contacts Paths Finset Partial.Flex.Wide
open scoped Classical
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ} {g : H → Status}
    {F : (H → Run) → ℚ} {B z : ℚ}

theorem uniqueMenu (v : Status) (u b : ℕ) : (Paired.menu v u b).Nodup := by
  have ok : ∀ i : Fin 5,(Run.dark :: active i.val).Nodup := by decide +kernel
  unfold Paired.menu
  split
  · decide +kernel
  exact ok ⟨starts u b,by unfold starts;split_ifs <;> omega⟩

theorem plainFactor {v : Status} (hu : Width u) (h : regular b v) (hz : 0 ≤ z) :
    ∑ r ∈ (Paired.menu v u b).toFinset, single u b z none v (.plain r) ≤ 1+z/32 := by
  have eq : (∑ r ∈ (Paired.menu v u b).toFinset, single u b z none v (.plain r)) =
      factor u b z none v (fun _ => false) := by
    rw [List.sum_toFinset _ (uniqueMenu ..),asList,offers,List.map_map]
    rfl
  rw [eq]
  cases he : v.live with
  | false => exact free hu (empty u b h) hz he _
  | true =>
    have e : v=.centered := by cases v <;> simp [Status.live] at he ⊢
    rw [e,center]
    linarith

def plainKeep (u b k : ℕ) (g : H → Status) (F : (H → Run) → ℚ) :=
  ∑ r ∈ available u b g,(∏ j,fee u b (g j) (r j))*
    (if count g (Choice.plain ∘ r) < k then F r else 0)

theorem plainBound (hu : Width u) (h : domain b g) (hz : 1 ≤ z)
    (hB : 0 ≤ B) (cap : ∀ r ∈ available u b g,F r ≤ B) :
    totalFee u b g F ≤ plainKeep u b k g F + B/z^k * (1+z/32)^Fintype.card H := by
  have zp : 0 < z := by linarith
  let D := fun j r => single u b z none (g j) (.plain r)
  have pos (j r) : 0 ≤ D j r := by
    unfold D single
    exact mul_nonneg (costPos ..) (by split <;> positivity)
  have e : (∑ r ∈ available u b g,∏ j,D j (r j)) ≤ (1+z/32)^Fintype.card H := by
    unfold available
    rw [←prod_univ_sum,←card_univ,←prod_const]
    exact prod_le_prod (fun j _ => sum_nonneg (fun r _ => pos j r))
      (fun j _ => plainFactor hu (h j) zp.le)
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left e (by positivity)))
  unfold totalFee plainKeep
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro r hr
  split
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (prod_nonneg fun j _ => pos j _))
  rename_i hcount
  rw [mul_zero,zero_add]
  have p : (∏ j,fee u b (g j) (r j))*z^k ≤ ∏ j,D j (r j) := by
    unfold D single
    rw [prod_mul_distrib,←prod_filter,prod_const]
    apply mul_le_mul (prod_le_prod (fun _ _ => costPos ..) (fun _ _ => markCost ..)) _
      (by positivity) (prod_nonneg fun _ _ => costPos ..)
    apply pow_le_pow_right₀ hz
    simpa only [count,extra,Function.comp_apply,true_and] using not_lt.mp hcount
  calc
    _ ≤ (∏ j,fee u b (g j) (r j))*B :=
      mul_le_mul_of_nonneg_left (cap r hr) (prod_nonneg fun _ _ => costPos ..)
    _ = B/z^k*((∏ j,fee u b (g j) (r j))*z^k) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left p (by positivity)

#print axioms plainBound
end

section
open Contacts Paths Finset Partial Partial.Flex.Wide
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
variable {H : Type} [Fintype H] [DecidableEq H] {u k : ℕ} {g : H → Status}
    {z : ℚ} {m : Mask} {C : RowCost H}

def boundOf {T : Type} (s : Finset T) (f : T → ℚ) :=
  (insert 0 (s.image f)).sup' (insert_nonempty ..) id

theorem boundPos {T : Type} (s : Finset T) (f : T → ℚ) : 0 ≤ boundOf s f :=
  le_sup' (f:=id) (mem_insert_self ..)

theorem boundGe {T : Type} (s : Finset T) (f : T → ℚ) {t : T} (h : t ∈ s) :
    f t ≤ boundOf s f :=
  le_sup' (f:=id) (mem_insert_of_mem (mem_image_of_mem f h))

def lastCost (u k : ℕ) (z : ℚ) (C : RowCost H) : Strategy H :=
  fun m g r =>
    let v := afterwards 7 g defer r
    let F := C m g r
    plainKeep u 8 k v F + boundOf (available u 8 v) F / z^k * (1+z/32)^Fintype.card H

def peak (g : H → Status) (u : ℕ) (f : Fin 4 → Bool) (l : Mask) (F : (H → Choice) → ℚ) :=
  boundOf (univ : Finset (Σ a : Labeling l H,Choices g u 7 f (role a))) (fun j => F (picked j.2))

theorem peakGe (g : H → Status) (u : ℕ) (f : Fin 4 → Bool) (l : Mask)
    (F : (H → Choice) → ℚ) (a : Labeling l H) (i : Choices g u 7 f (role a)) :
    F (picked i) ≤ peak g u f l F := by
  let I := Σ x : Labeling l H,Choices g u 7 f (role x)
  let y : I := ⟨a,i⟩
  have e := boundGe (univ : Finset I) (fun j => F (picked j.2)) (t:=y) (mem_univ y)
  exact e

def perMask (g : H → Status) (u k : ℕ) (z : ℚ) (f : Fin 4 → Bool)
    (l m : Mask) (C : RowCost H) :=
  let F := lastCost u k z C m g
  let B := peak g u f l F
  jointSum g u 7 f l defer (kept (b:=7) k l g (afterCost 7 m (lastCost u k z C m) g)) /
    (radix 7:ℚ)^Fintype.card H + allowance (Fintype.card H) k l z (B/rebate l)

omit [Fintype H] [DecidableEq H] in
theorem afterBound {B : ℚ} (hB : 0 ≤ B)
    {V : Amount H} (r : H → Choice) (t : H → Fin (radix 7))
    (h : V g r ≤ B) :
    afterCost 7 m V g r t ≤ B := by
  have : Nonempty (Fin (radix 7)) := ⟨⟨0,(Paths.limits 7).1⟩⟩
  have one (P : Fin (radix 7) → Prop) : avg (fun i => Masks.ind (P i)) ≤ 1 := by
    rw [← avgConst (A:=Fin (radix 7)) 1]
    apply avgMono
    intro i
    unfold Masks.ind
    split <;> norm_num
  unfold afterCost
  apply le_trans (mul_le_mul_of_nonneg_left h (nonnegAvg _))
  exact (mul_le_mul_of_nonneg_right (one _) hB).trans (by rw [one_mul])

theorem maskBound (hu : Width u) (h : domain 7 g) (k : ℕ) (hz : 1 ≤ z)
    (f : Fin 4 → Bool) (l m : Mask) (C : RowCost H) :
    jointSum g u 7 f l defer (afterCost 7 m (costRows u C m) g) /
      (radix 7:ℚ)^Fintype.card H ≤ perMask g u k z f l m C := by
  let F := lastCost u k z C m g
  let B := peak g u f l F
  have nn : 0 ≤ B := boundPos ..
  let V := afterCost 7 m (costRows u C m) g
  let R := fun r t => min B (V r t)
  have cap (a : Labeling l H) (i : Choices g u 7 f (role a)) :
      costRows u C m g (picked i) ≤ F (picked i) := by
    exact plainBound hu (next h i) hz (boundPos ..) (fun _ hr => boundGe _ _ hr)
  have eq : jointSum g u 7 f l defer V = jointSum g u 7 f l defer R := by
    unfold jointSum
    refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => sum_congr rfl fun t _ => ?_
    have lim := peakGe g u f l F a i
    have le : V (picked i) t ≤ B := afterBound (m:=m) (g:=g) (V:=costRows u C m) nn (picked i) t ((cap a i).trans lim)
    exact congrArg (fun x => (∏ j,cost (g j) u 7 (defer (picked i) j) (picked i j))*x) (min_eq_right le).symm
  change jointSum g u 7 f l defer V / _ ≤ _
  rw [eq]
  apply (deferredCut (m:=l) (f:=f) hu h k hz nn
    (V:=R) (fun _ _ => min_le_left ..)).trans
  unfold perMask
  dsimp only
  apply add_le_add _ le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold jointSum
  refine sum_le_sum fun a _ => sum_le_sum fun i _ => sum_le_sum fun t _ => ?_
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => costPos ..)
  unfold kept
  split
  · exact (min_le_right B (V (picked i) t)).trans (mul_le_mul_of_nonneg_left (cap a i)
      (nonnegAvg (fun y => matchesMask 7 m (picked i) t y)))
  exact le_rfl

#print axioms maskBound
end

open Contacts Paths Finset Partial Partial.Flex.Wide.History2754
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
variable {H : Type} [Fintype H] [DecidableEq H] {u k : ℕ} {g : H → Status}
    {z : ℚ} {m : Mask} {C : RowCost H}

def endFee (u k : ℕ) (z : ℚ) (d : Fin 4) (C : RowCost H) (x : Bits 4) : Cut.Bill H :=
  fun i g => max 0 (∑ m ∈ Partial.missing d,perMask g u k z (stencil 7 x) (Partial.due i d m) m C)

theorem exitCompare (hu : Width u) (h : domain 7 g) (k : ℕ) (hz : 1 ≤ z)
    (d : Fin 4) (C : RowCost H) (x : Bits 4) (i : Bool) :
    Witness.maskedExit u d (costRows u C) x i g ≤ endFee u k z d C x i g :=
  max_le_max le_rfl (sum_le_sum fun m _ => maskBound hu h k hz _ _ m C)

theorem rollCompare {b : Fin 11} {Y Y' : Bits 4 → Cut.Bill H}
    (low : ∀ g,domain b.val g → ∀ x i,Y x i g ≤ Y' x i g)
    (a : ℕ) (ha : a ≤ b.val) (i s : Bool) (g : H → Status) (h : domain (b.val-a) g) :
    roll u b Y a i s g ≤ roll u b Y' a i s g := by
  induction a generalizing i s g with
  | zero => exact avgMono (fun x => low g h x i)
  | succ a ih =>
    rw [roll,roll]
    apply avgMono
    intro f
    rw [linear,linear,restrictFee h,restrictFee (F:=roll u b Y' a) h]
    apply increase (u:=u) (b:=b.val-(a+1)) (x:=f) (mark:=defer)
      (F:=fun l o v => if domain (b.val-(a+1)+1) v then roll u b Y a l o v else 0)
      (G:=fun l o v => if domain (b.val-(a+1)+1) v then roll u b Y' a l o v else 0)
    intro l o v
    split
    · rename_i e
      apply ih (by omega)
      rw [show b.val-a=b.val-(a+1)+1 by omega]
      exact e
    exact le_rfl

def limited (u k : ℕ) (z : ℚ) (d : Fin 4) (C : RowCost H) :=
  let Y := endFee u k z d C
  clipped u 7 Y k z (maximum 7 Y)

theorem limitedBound (hu : Width u) (hq : Fintype.card H ≤ 28)
    (k : ℕ) (hz : 1 ≤ z) (d : Fin 4) (C : RowCost H) :
    Witness.maskedRaw u d (costRows u C) ≤ limited u k z d C := by
  apply le_trans _ (clippedBound k hz hu hq 7 (endFee u k z d C))
  unfold Witness.maskedRaw normalized numerator
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply rollCompare (b:=7) (fun _ h x i => exitCompare hu h k hz d C x i) _ le_rfl
  intro j
  unfold rootGroup
  split <;> trivial

#print axioms limitedBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
