import Uniform2754CompleteRecordRead
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

theorem perm_add (xs ys : Sizes) : perm (xs ++ ys) = perm xs * perm ys := by
  induction xs with
  | nil => simp [perm]
  | cons p xs ih => simp [perm,ih,mul_assoc]

theorem draws_add (b : Bool) (xs ys : Sizes) :
    draws b (xs ++ ys) = draws b xs + draws b ys := by
  induction xs with
  | nil => simp [Colors.draws]
  | cons p xs ih => simp [Colors.draws,ih,add_assoc]

theorem returns_add (xs ys : Sizes) (h : xs.length % 2 = 0) :
    returnTotal (xs ++ ys) = returnTotal xs + returnTotal ys := by
  match xs with
  | [] => simp [returnTotal]
  | [_] => simp at h
  | a::b::zs =>
    simp only [List.length_cons] at h
    simp only [List.cons_append,returnTotal,returns_add zs ys (by omega),add_assoc]

def recordPrice (s r : ℕ) (a : Fin 4) (u : RecordCode) :=
  sketchCost s a u.1 * sketchFee s r a stopFee u.1 u.2.1 / (perm u.2.1 : ℚ)

def prependRecord (u : RecordCode) (w : SlotWord) : SlotWord :=
  (u.1::w.1,u.2.1 ++ w.2)

theorem ticket_nn (s : ℕ) (a : Fin 4) (g : ℕ) (ks : List ℕ) :
    0 ≤ ticketCost s a g (ks.map fun k => ((),k)) := by
  induction ks generalizing g with
  | nil => simp [ticketCost]
  | cons k ks ih =>
    rw [List.map_cons,ticketCost]
    exact mul_nonneg (le_min (by norm_num) (by positivity)) (ih _)

theorem record_nn {s r c : ℕ} {a : Fin 4} {policy : Policy} {u : RecordCode}
    (h : u ∈ recordCodes s q a policy r g c) : 0 ≤ recordPrice s r a u := by
  refine div_nonneg (mul_nonneg ?_ (record_read h).nn) (Nat.cast_nonneg _)
  cases u.1 with
  | none => exact zero_le_one
  | some e => exact ticket_nn s a _ _

theorem marker_product {s r c : ℕ} {a : Fin 4} {policy : Policy} {u : RecordCode}
    (h : u ∈ recordCodes s q a policy r g c) (m : Mask) (w : SlotWord) :
    markerPrice s r (a::m) (prependRecord u w) =
      recordPrice s r a u * markerPrice s r m w := by
  have t := (record_read h).join (layoutFee s r m w.1) w.2
  simp only [markerPrice,prependRecord,layoutCost,layoutFee,recordPrice,perm_add,Nat.cast_mul]
  rw [t,div_mul_div_comm]
  ring

#print axioms marker_product

def charge (L : FeeReader) (xs : Sizes) :=
  max (L stopFee xs / (perm xs : ℚ)) 0

def pairCharge (v : Visit) := charge (fun E => visitFee v (fun _ => E))

theorem charge_nn (L : FeeReader) (xs : Sizes) : 0 ≤ charge L xs := le_max_right _ _

theorem charge_eq {L : FeeReader} {xs : Sizes} (h : ReadsPairs L xs) :
    charge L xs = L stopFee xs / (perm xs : ℚ) :=
  max_eq_left (div_nonneg h.nn (Nat.cast_nonneg _))

theorem pair_charge (v : Visit) (x y : ℕ) (a b : Bool) :
    pairCharge v [(a,x),(b,y)] =
      v.fee 1 true ^ x * v.fee 1 false ^ y / (x.factorial * (y.factorial : ℚ)) := by
  have h : 0 ≤ v.fee 1 true ^ x * v.fee 1 false ^ y :=
    mul_nonneg (pow_nonneg (visit_nn v true) _) (pow_nonneg (visit_nn v false) _)
  simp only [pairCharge,charge,visitFee,stopFee,perm,mul_one,Nat.cast_mul]
  exact max_eq_left (div_nonneg h (by positivity))

theorem charge_visit (v : Visit) (L : ℕ → FeeReader) {m : ℕ} {xs : Sizes}
    (h : xs ∈ pairSizes v m) (ys : Sizes) :
    charge (fun E => visitFee v (fun k => L k E)) (xs ++ ys) =
      pairCharge v xs * charge (L m) ys := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  have e := Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hx))
  unfold charge
  rw [mul_max_of_nonneg _ _ (show 0 ≤ pairCharge v _ from charge_nn _ _),mul_zero,
    pair_charge,div_mul_div_comm]
  simp only [List.cons_append,List.nil_append,visitFee,e,perm,
    Nat.cast_mul,mul_assoc]

#print axioms charge_visit

section
variable {I J : Type} [DecidableEq J]

theorem covered_sum (A : Finset I) (g : I → J) (f : J → ℚ) (nn : ∀ z, 0 ≤ f z) :
    ∑ j ∈ A.image g, f j ≤ ∑ i ∈ A, f (g i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [image_insert,sum_insert ha]
    by_cases h : g a ∈ A.image g
    · rw [insert_eq_of_mem h]
      exact ih.trans (le_add_of_nonneg_left (nn _))
    rw [sum_insert h]
    exact add_le_add le_rfl ih

theorem covered_union (A : Finset I) (B : I → Finset J) (f : J → ℚ) (nn : ∀ z, 0 ≤ f z) :
    ∑ j ∈ A.biUnion B, f j ≤ ∑ i ∈ A, ∑ j ∈ B i, f j := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have ins : (insert a A).biUnion B = B a ∪ A.biUnion B := by ext x; simp
    rw [ins,sum_insert ha]
    have e : (∑ j ∈ B a ∪ A.biUnion B, f j) + (∑ j ∈ B a ∩ A.biUnion B, f j) =
        (∑ j ∈ B a, f j) + ∑ j ∈ A.biUnion B, f j := sum_union_inter
    have pos : 0 ≤ ∑ j ∈ B a ∩ A.biUnion B, f j := sum_nonneg fun _ _ => nn _
    linarith

end

#print axioms covered_union

abbrev MarkerTest := ℕ → ℕ → ℕ → ℚ

def tally (E : MarkerTest) (xs : Sizes) :=
  E (sizeTotal xs) (draws false xs) (returnTotal xs)

def offsetTest (E : MarkerTest) (xs : Sizes) : MarkerTest :=
  fun j l r => E (sizeTotal xs + j) (draws false xs + l) (returnTotal xs + r)

theorem tally_append (E : MarkerTest) (xs ys : Sizes) (h : xs.length % 2 = 0) :
    tally E (xs ++ ys) = tally (offsetTest E xs) ys := by
  simp only [tally,offsetTest,sizeTotal,List.map_append,List.sum_append,draws_add,returns_add xs ys h]

def wordPrice (s r : ℕ) (m : Mask) (E : MarkerTest) (w : SlotWord) :=
  max (markerPrice s r m w) 0 * tally E w.2

theorem word_step {s r c : ℕ} {a : Fin 4} {policy : Policy} {u : RecordCode}
    (h : u ∈ recordCodes s q a policy r g c) (m : Mask) (E : MarkerTest) (w : SlotWord) :
    wordPrice s r (a::m) E (prependRecord u w) =
      recordPrice s r a u * wordPrice s r m (offsetTest E u.2.1) w := by
  have e := mul_max_of_nonneg (markerPrice s r m w) (0:ℚ) (record_nn h)
  rw [mul_zero] at e
  rw [wordPrice,marker_product h,← e,wordPrice,mul_assoc]
  exact congrArg (fun t => recordPrice s r a u * (max (markerPrice s r m w) 0 * t))
    (tally_append E u.2.1 w.2 (record_read h).even)

def slotTest (s r q f : ℕ) (M : Menu) (m : Mask) (c : ℕ) (E : MarkerTest) :=
  ∑ w ∈ slotCodes s r q f M m c, wordPrice s r m E w

theorem slot_step (s r q f : ℕ) (M : Menu) (a : Fin 4) (m : Mask) (c : ℕ)
    (E : MarkerTest) (nn : ∀ j l y, 0 ≤ E j l y) :
    slotTest s r q f M (a::m) c E ≤
      ∑ u ∈ recordCodes s q a (M a c) r (Wide.Repair.quota s q f a c) c,
        recordPrice s r a u * slotTest s r q f M m u.2.2 (offsetTest E u.2.1) := by
  have pos (w : SlotWord) : 0 ≤ wordPrice s r (a::m) E w :=
    mul_nonneg (le_max_right _ _) (nn _ _ _)
  rw [slotTest,slotCodes]
  refine (covered_union _ _ _ pos).trans (sum_le_sum fun u hu => ?_)
  refine (covered_sum _ _ _ pos).trans ?_
  rw [slotTest,mul_sum]
  exact sum_le_sum fun w _ => (word_step hu m E w).le

#print axioms slot_step

def slotFold (s r q f : ℕ) (M : Menu) : Mask → ℕ → MarkerTest → ℚ
  | [], _, E => E 0 0 0
  | a::m,c,E =>
    ∑ u ∈ recordCodes s q a (M a c) r (Wide.Repair.quota s q f a c) c,
      recordPrice s r a u * slotFold s r q f M m u.2.2 (offsetTest E u.2.1)

theorem fold_bound (s r q f : ℕ) (M : Menu) (m : Mask) (c : ℕ)
    (E : MarkerTest) (nn : ∀ j l y, 0 ≤ E j l y) :
    slotTest s r q f M m c E ≤ slotFold s r q f M m c E := by
  induction m generalizing c E with
  | nil =>
    simp [slotTest,slotCodes,wordPrice,markerPrice,layoutCost,layoutFee,perm,
      tally,sizeTotal,Colors.draws,returnTotal,slotFold]
  | cons a m ih =>
    rw [slotFold]
    refine (slot_step s r q f M a m c E nn).trans (sum_le_sum fun u hu => ?_)
    exact mul_le_mul_of_nonneg_left (ih _ _ (fun _ _ _ => nn _ _ _)) (record_nn hu)

def requested (σ : CarrierAccept.Shape) : MarkerTest :=
  fun j l y => if j = σ.2.2.2.1 ∧ l + σ.2.2.2.2.1 = σ.2.2.2.1 ∧ y = σ.2.2.2.2.2 then 1 else 0

theorem slot_bound (s r q f : ℕ) (M : Policies) (p : Census) (σ : CarrierAccept.Shape)
    (m : Mask) :
    (slotPoly r q f s M p σ m).value ≤
      slotFold s r q f (M s (p.b+p.c+p.d)) m (σ.1+σ.2.1) (requested σ) := by
  have e : (slotPoly r q f s M p σ m).value =
      slotTest s r q f (M s (p.b+p.c+p.d)) m (σ.1+σ.2.1) (requested σ) := by
    simp only [Polynomial.value,slotPoly,slotSupport,sum_filter,slotTest,wordPrice,
      tally,requested,mul_ite,mul_one,mul_zero]
  rw [e]
  exact fold_bound _ _ _ _ _ _ _ _ (by intros; unfold requested; split <;> norm_num)

#print axioms slot_bound

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
