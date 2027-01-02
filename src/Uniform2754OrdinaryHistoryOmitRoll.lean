import Uniform2754OrdinaryHistoryOmit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 13000
section
open Contacts Paths Finset
open scoped Classical
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ} {g : H → Status}
    {m : Mask} {f : Fin 4 → Bool} {B E z : ℚ}

theorem baseAllowance {q : ℕ} (hq : q ≤ 28) (hE : 0 ≤ E) :
    allowance q 0 m 1 E ≤ E*(5/2)*(49/256:ℚ)^m.card := by
  apply (bound28 hq (by norm_num) hE).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by norm_num) hE) (by positivity)

theorem omitJoint (hu : Width u) (h : domain b g) (un : unique g) (hq : Fintype.card H ≤ 28)
    (hz : 1 ≤ z) (hB : 0 ≤ B) (hE : 0 ≤ E)
    {V W : (H → Choice) → (H → Fin (radix b)) → ℚ}
    (cap : ∀ a : Labeling m H,∀ i : Choices g u b f (role a),∀ t,V (picked i) t ≤ B)
    (le : ∀ a : Labeling m H,∀ i : Choices g u b f (role a),∀ t,
      V (picked i) t ≤ W (picked i) t + E) :
    jointSum g u b f m defer V / (radix b:ℚ)^Fintype.card H ≤
    jointSum g u b f m defer (kept (b:=b) k m g W) / (radix b:ℚ)^Fintype.card H +
      (E*(5/2)+B*err k z)*(49/256:ℚ)^m.card := by
  let A := fun (r : H → Choice) (_ : H → Fin (radix b)) => if count g r < 0+m.card*2 then 0 else E
  let D := fun (r : H → Choice) (_ : H → Fin (radix b)) => if count g r < k+m.card*2 then 0 else B
  have pa := (pricedJoint (m:=m) (k:=0) (z:=1) (V:=A) hu (fun j => empty u b (h j))
    (by norm_num) hE f defer (fun _ _ => by unfold A;split;exact hE;exact le_rfl) (fun _ _ hr => if_pos hr)).trans (baseAllowance hq hE)
  have pd := (cheapJoint (m:=m) (k:=k) (V:=D) un hu (fun j => empty u b (h j))
    hz hB f defer (fun _ _ => by unfold D;split;exact hB;exact le_rfl)
    (fun r _ hr => if_pos hr)).trans (cheap28 hq hz hB)
  rw [add_mul,←add_assoc]
  apply le_trans _ (add_le_add (add_le_add le_rfl pa) pd)
  rw [←add_div,←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold jointSum
  simp only [←sum_add_distrib]
  refine sum_le_sum fun a _ => sum_le_sum fun i _ => sum_le_sum fun t _ => ?_
  rw [←mul_add,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => costPos ..)
  unfold kept A D
  rw [zero_add,if_neg (not_lt.mpr (obligated i))]
  split
  · simpa using le a i t
  simpa using (cap a i t).trans (le_add_of_nonneg_left hE)
#print axioms omitJoint
end

section
open Contacts Paths Finset
open scoped Classical
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {g : H → Status}
    {F G : Paired.Local H} {B E z : ℚ}

theorem omitStep (hu : Width u) (h : domain b g) (un : unique g) (hq : Fintype.card H ≤ 28)
    (k : ℕ) (hz : 1 ≤ z) (f : Bits 4) (i s : Bool) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (cap : ∀ l o v,domain (b+1) v → F l o v ≤ B)
    (le : ∀ l o v,domain (b+1) v → unique v → F l o v ≤ G l o v + E) :
    linear u b f defer F i s g ≤
      keepFee u b k (stencil b f) defer (fun _ => G) i s g + (9*E + 4*B*err k z) := by
  let W := fun (d : Mask) => quoteWord b d (G (pending d) (paid s d)) g defer
  let V := fun (d : Mask) => quoteWord b d (F (pending d) (paid s d)) g defer
  have t (d : Mask) (a : Labeling (needMask i d) H)
      (e : Choices g u b (stencil b f) (role a)) (r : H → Fin (radix b)) :
      V d (picked e) r ≤ B ∧ V d (picked e) r ≤ W d (picked e) r + E := by
    let A := fun y => matchesMask b d (picked e) r y
    have q : avg (fun j => Masks.ind (A j)) ≤ 1 := avgOne fun _ => by unfold Masks.ind;split <;> norm_num
    constructor
    · exact (mul_le_mul_of_nonneg_left (cap _ _ _ (next h e)) (nonnegAvg A)).trans
        (mul_le_of_le_one_left hB q)
    apply (mul_le_mul_of_nonneg_left (le _ _ _ (next h e) (retainUnique h un e)) (nonnegAvg A)).trans
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left hE q)
  unfold linear advanceFee keepFee
  apply le_trans (sum_le_sum (s:=univ) fun d _ => omitJoint (k:=k)
    (V:=V d) (W:=W d) (m:=needMask i d) (f:=stencil b f) hu h un hq hz hB hE
    (fun a e r => (t d a e r).1) (fun a e r => (t d a e r).2))
  rw [sum_add_distrib,←mul_sum,needPower]
  apply add_le_add le_rfl
  have pp := mul_nonneg hB (errPos (k:=k) hz)
  cases i <;> norm_num <;> linarith

#print axioms omitStep
end

section
open Contacts Paths Finset Partial Partial.Flex.Wide
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
variable {H : Type} [Fintype H] [DecidableEq H] {u : ℕ} {g : H → Status} {z : ℚ}

def lastKept (u k : ℕ) (C : RowCost H) : Strategy H :=
  fun m g r => plainKeep u 8 k (afterwards 7 g defer r) (limitedRow C m g r)

def maskKept (g : H → Status) (u k : ℕ) (f : Fin 4 → Bool) (l m : Mask) (C : RowCost H) :=
  jointSum g u 7 f l defer (kept (b:=7) k l g (afterCost 7 m (lastKept u k C m) g)) /
    (radix 7:ℚ)^Fintype.card H

def maskUnit (g : H → Status) (u : ℕ) (f : Fin 4 → Bool) (l m : Mask) (C : RowCost H) :=
  jointSum g u 7 f l defer (afterCost 7 m (costRows u (limitedRow C) m) g) /
    (radix 7:ℚ)^Fintype.card H

theorem maskLimit (hu : Width u) (h : domain 7 g) (hq : Fintype.card H ≤ 28)
    (f : Fin 4 → Bool) (l m : Mask) (C : RowCost H)
    (a : Labeling l H) (i : Choices g u 7 f (role a)) (t : H → Fin (radix 7)) :
    afterCost 7 m (costRows u (limitedRow C) m) g (picked i) t ≤ 3 :=
  afterBound (by norm_num) _ _ (unitTotal hu (next h i) hq (fun _ _ => min_le_right ..))

theorem maskNine (hu : Width u) (h : domain 7 g) (hq : Fintype.card H ≤ 28)
    (f : Fin 4 → Bool) (l m : Mask) (C : RowCost H) :
    maskUnit g u f l m C ≤ 9 := by
  let A := fun (r : H → Choice) (_ : H → Fin (radix 7)) => if count g r < 0+l.card*2 then (0:ℚ) else 3
  have ha := (pricedJoint (m:=l) (k:=0) (z:=1) (V:=A) hu (fun j => empty u 7 (h j))
    (by norm_num) (by norm_num : (0:ℚ) ≤ 3) f defer
    (fun _ _ => by unfold A;split <;> norm_num) (fun _ _ hr => if_pos hr)).trans
      (baseAllowance hq (by norm_num))
  apply le_trans _ (ha.trans ((mul_le_of_le_one_right (by norm_num)
    (pow_le_one₀ (by norm_num) (by norm_num))).trans (by norm_num)))
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun a _ => sum_le_sum fun i _ => sum_le_sum fun t _ => ?_
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => costPos ..)
  unfold A
  rw [zero_add,if_neg (not_lt.mpr (obligated i))]
  exact maskLimit hu h hq f l m C a i t

theorem omitMask (hu : Width u) (h : domain 7 g) (un : unique g) (hq : Fintype.card H ≤ 28)
    (k : ℕ) (hz : 1 ≤ z) (f : Fin 4 → Bool) (l m : Mask) (C : RowCost H) :
    maskUnit g u f l m C ≤ maskKept g u k f l m C + 6*err k z := by
  have p : 0 ≤ err k z := errPos hz
  unfold maskUnit maskKept
  apply le_trans (omitJoint (k:=k) hu h un hq hz (by norm_num : (0:ℚ) ≤ 3) p
    (maskLimit hu h hq f l m C) (W:=afterCost 7 m (lastKept u k C m) g) ?_)
  · apply add_le_add le_rfl
    apply (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans
    linarith
  intro a i t
  have v : costRows u (limitedRow C) m g (picked i) ≤ lastKept u k C m g (picked i) + err k z := by
    have zp : 0 < z := by linarith
    apply (cheapPlain (k:=k) (retainUnique h un i) hu (next h i) hz zero_le_one
      (fun _ _ => min_le_right ..)).trans
    apply add_le_add le_rfl
    unfold err
    rw [one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith) hq) (by norm_num)) (by positivity)
  let A := fun y => matchesMask 7 m (picked i) t y
  apply (mul_le_mul_of_nonneg_left v (nonnegAvg A)).trans
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_left p (avgOne fun _ => by unfold Masks.ind;split <;> norm_num))

#print axioms maskNine
#print axioms omitMask
end

section
open Contacts Paths Finset Partial Partial.Flex.Wide.History2754
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
variable {H : Type} [Fintype H] [DecidableEq H] {u : ℕ} {g : H → Status}
    {z : ℚ}

def exitKept (u k : ℕ) (d : Fin 4) (C : RowCost H) (x : Bits 4) : Cut.Bill H :=
  fun i g => max 0 (∑ m ∈ Partial.missing d,maskKept g u k (stencil 7 x) (Partial.due i d m) m C)

theorem exitLimit (hu : Width u) (h : domain 7 g) (hq : Fintype.card H ≤ 28)
    (d : Fin 4) (C : RowCost H) (x : Bits 4) (i : Bool) :
    Witness.maskedExit u d (costRows u (limitedRow C)) x i g ≤ 72 := by
  apply max_le (by norm_num)
  apply le_trans (sum_le_sum (fun m _ => maskNine hu h hq (stencil 7 x) (Partial.due i d m) m C))
  rw [sum_const,eightMasks,nsmul_eq_mul]
  norm_num

theorem omitExit (hu : Width u) (h : domain 7 g) (un : unique g) (hq : Fintype.card H ≤ 28)
    (k : ℕ) (hz : 1 ≤ z) (d : Fin 4) (C : RowCost H) (x : Bits 4) (i : Bool) :
    Witness.maskedExit u d (costRows u (limitedRow C)) x i g ≤ exitKept u k d C x i g + 48*err k z := by
  have p : 0 ≤ err k z := errPos hz
  unfold exitKept
  apply max_le (add_nonneg (le_max_left ..) (by positivity))
  apply le_trans (sum_le_sum (fun m _ => omitMask hu h un hq k hz (stencil 7 x) (Partial.due i d m) m C))
  rw [sum_add_distrib,sum_const,eightMasks,nsmul_eq_mul]
  exact add_le_add (le_max_right ..) (by push_cast;exact le_of_eq (by ring))

#print axioms exitLimit
#print axioms omitExit
end

open Contacts Paths Finset Partial.Flex.Wide.History2754
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
variable {H : Type} [Fintype H] [DecidableEq H] {u : ℕ} {z : ℚ}

def keptRoll (u k : ℕ) (d : Fin 4) (C : RowCost H) : ℕ → Paired.Local H
  | 0 => fun i _ g => avg fun f => exitKept u k d C f i g
  | a+1 => fun i s g =>
    let c := 7-(a+1)
    avg fun f => keepFee u c k (stencil c f) defer (fun _ => keptRoll u k d C a) i s g

def surcharge (a k : ℕ) (z : ℚ) := 9^a * (48+(a:ℚ)*32) * err k z

theorem omitRoll (hu : Width u) (hq : Fintype.card H ≤ 28)
    (k : ℕ) (hz : 1 ≤ z) (d : Fin 4) (C : RowCost H)
    (a : ℕ) (ha : a ≤ 7) (i s : Bool) (g : H → Status) (h : domain (7-a) g) (un : unique g) :
    roll u 7 (Witness.maskedExit u d (costRows u (limitedRow C))) a i s g ≤
      keptRoll u k d C a i s g + surcharge a k z := by
  let Y := Witness.maskedExit u d (costRows u (limitedRow C))
  have exit (i v) (hv : domain (7:Fin 11).val v) : (avg fun f => Y f i v) ≤ 72 := by
    apply (avgMono (fun f => exitLimit hu hv hq d C f i)).trans
    rw [avgConst]
  induction a generalizing i s g with
  | zero =>
    rw [roll,keptRoll]
    apply (avgMono (fun f => omitExit hu h un hq k hz d C f i)).trans
    rw [avgPlus,avgConst]
    simp [surcharge]
  | succ a ih =>
    rw [roll,keptRoll]
    have e : 7-(a+1)+1=7-a := by omega
    have cap (i s v) (r : domain (7-(a+1)+1) v) :
        roll u 7 Y a i s v ≤ 9^a * 72 :=
      rollCap (b:=7) hu hq (by norm_num) exit a (show a ≤ 7 by omega) i s v (e ▸ r)
    have le (i s v) (r : domain (7-(a+1)+1) v) (t : unique v) :
        roll u 7 Y a i s v ≤ keptRoll u k d C a i s v + surcharge a k z :=
      ih (by omega) i s v (e ▸ r) t
    have p : 0 ≤ surcharge a k z := mul_nonneg (by positivity) (errPos hz)
    apply (avgMono (fun f => omitStep hu h un hq k hz f i s (by positivity) p cap le)).trans
    rw [avgPlus,avgConst]
    apply add_le_add le_rfl
    unfold surcharge
    rw [pow_succ,Nat.cast_succ]
    exact le_of_eq (by ring)

#print axioms omitRoll
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
