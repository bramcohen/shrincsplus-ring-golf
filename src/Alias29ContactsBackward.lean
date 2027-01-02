import Alias29ContactsDebit
import Alias29BlockSum
namespace Short2755.Primary.RootGame.Alias29.Reentry
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
section
open Finset Contacts Paths
open scoped Classical
theorem opNonneg (F : Next) (nz : ∀ y j, 0 ≤ F y j)
    (b k r : ℕ) (y : Count) (h t n : ℕ) (flags : ℕ → Prop) :
    0 ≤ ordinaryPay b k r F y h t n flags := by
  rw [ordinaryPay]
  split
  · exact nz _ _
  split
  · exact mul_nonneg (by positivity) (nz _ _)
  rw [regular,Frame.gridPay]
  exact sum_nonneg fun j _ => mul_nonneg (by positivity) (div_nonneg (nz _ _) (by positivity))

theorem xpNonneg (F : Next) (nz : ∀ y j, 0 ≤ F y j)
    (b k : ℕ) (y : Count) (t n : ℕ) (flags : ℕ → Prop) :
    0 ≤ extraPay b k F y t n flags := by
  rw [extraPay]
  split
  · exact le_rfl
  rw [extra]
  refine sum_nonneg fun j _ => ?_
  unfold Frame.slotPay markUnit
  have z := nz y 0
  split_ifs <;> positivity

variable {H : Type} [Fintype H] [DecidableEq H] (p : H → Path) (v : Word44)
  (b : Fin 11) (i : ℕ) (z : H → Fin (radix b.val))
  {m d x : ℚ} {g : H → Stage} (o : Overlay b.val g)
  {r : H → Run} (y : Count)
local notation "w" => fromRoute v
local notation "fr" => directionFrame p (fromRoute v) b.val z
local notation "next" => balance p v m d x (b.val+1)
local notation "t" => Finset.card (moving r)
local notation "n" => Frame.outcome b.val r z

variable (hm : 0 ≤ m) (hd : 0 ≤ d) (hx : 0 ≤ x)
    (models : ∀ j, Models (p j) (fromRoute v) (4*b.val) (r j))
    (live : ∀ j, (p j).site (4*b.val) = (fromRoute v).site (4*b.val) ↔ (g j).live=true)
    (ends : liveAt p (fromRoute v) (4*(b.val+1)) ↔ y.k≠0)
include hm hd hx models live ends

theorem payFirst :
    primary p v b i z m d x ≤
    ordinaryPay b.val o.count.k i (fun _ => next) y (hit true r) t n (Frame.vacant r) := by
  have q := frameValue p v models z
  have e : (fr).r=radix b.val := rfl
  have l := debitLinear p v b i z hm hd hx
  have h := (fr).count
  rw [q,e] at h
  rw [Lanes.frac,q,e] at l
  rw [primary]
  split
  · exact opNonneg _ (fun _ a => balancePos p v hm hd hx _ a) ..
  rename_i ng
  rw [ordinaryPay]
  split
  · refine l.trans (mul_le_of_le_one_left (balancePos p v hm hd hx _ 0) ?_)
    exact div_le_one_of_le₀ (Nat.cast_le.mpr h) (by positivity)
  rename_i small
  split
  · exact l
  rename_i k
  by_cases z' : i=0 ∨ y.k=0
  · rw [regular_zero _ _ _ _ _ _ _ _ _ z' h]
    exact l
  have act := (liveCount p w o live).mpr k
  have off : ¬darkSpot p w b.val := fun gap => ng
    ⟨by rw [partEq p w models live];omega,act,ends.mpr (fun a => z' (Or.inr a)),gap⟩
  have q' := debitFine p v b i z hm hd hx (fun a => z' (Or.inl a)) act off
  have c : (fr).added=t-o.count.k-hit true r := by
    rw [directionFrame,fromEq]
    exact chargedRun p w models live
  refine q'.trans (le_of_eq ?_)
  simp only [Lanes.splitMass,q,e,c,regular,Frame.gridPay,laneUnit,laneIndex,if_neg z']
  rw [←Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun _ _ => by ring

theorem payExtra :
    vacantDebit p v b i z m d x ≤
    extraPay b.val o.count.k (fun _ => next) y t n (Frame.vacant r) := by
  rw [vacantDebit]
  split
  · rename_i u
    obtain ⟨h,act,last,gap⟩ := u
    rw [partEq p w models live] at h
    have k := (liveCount p w o live).mp act
    have a := ends.mp last
    obtain ⟨j,hj,empty⟩ := gap
    have f : Frame.vacant r j := by
      intro l
      exact physicalMark (models l) (mem_Icc.mp hj).1 (fun q => empty ⟨l,q⟩) _
    rw [extraPay,if_neg (by omega : ¬(t≥7 ∨ o.count.k=0)),extra]
    refine (debitLinear p v b i z hm hd hx).trans ?_
    have nz := balancePos p v hm hd hx (b.val+1) 0
    refine le_trans ?_ (single_le_sum (fun l _ => ?_) hj)
    · rw [Lanes.frac,frameValue p v models z,Frame.slotPay,if_pos f,markUnit,if_neg a]
      change (n:ℚ)/radix b.val * next 0 ≤ _
      exact le_of_eq (by ring)
    rw [Frame.slotPay,markUnit,if_neg a]
    split <;> positivity
  exact xpNonneg _ (fun _ j => balancePos p v hm hd hx _ j) ..

#print axioms payFirst
#print axioms payExtra
end

section
open Finset Paths
open scoped Classical
variable {X : Type} {S : Finset X} {p : X → ℕ → ℚ} {M : ℚ} {F : Next} {s : Count}
  (upper : ∀ j, j≤65 → ∑ x ∈ S, p x j ≤ M*F s j)
include upper
theorem linearOp (b k r h t n : ℕ) (flags : ℕ → Prop) :
    (∑ x ∈ S, ordinaryPay b k r (fun _ => p x) s h t n flags) ≤
      M*ordinaryPay b k r F s h t n flags := by
  by_cases a : t≥7
  · simp only [ordinaryPay,if_pos a]
    exact upper 0 (by decide)
  by_cases l : k=0
  · simp only [ordinaryPay,if_neg a,if_pos l,←mul_sum]
    rw [mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (upper 0 (by decide)) (by positivity)
  simp only [ordinaryPay,if_neg a,if_neg l,regular,Frame.gridPay,laneUnit]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  have u : laneIndex k r h t s.k j ≤ 65 := by
    rw [laneIndex];split
    · decide
    exact min_le_left .. 
  rw [←mul_sum,←sum_div,mul_left_comm M,←mul_div_assoc M]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (upper _ u) ?_) ?_ <;> positivity

theorem linearXp (b k t n : ℕ) (flags : ℕ → Prop) :
    (∑ x ∈ S, extraPay b k (fun _ => p x) s t n flags) ≤
      M*extraPay b k F s t n flags := by
  by_cases a : t≥7 ∨ k=0
  · simp [extraPay,a]
  by_cases l : s.k=0
  · simp [extraPay,a,extra,Frame.slotPay,markUnit,l]
  simp only [extraPay,if_neg a,extra,Frame.slotPay,markUnit,if_neg l]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  by_cases h : flags j
  · simp only [if_pos h,←mul_sum,←sum_div]
    rw [mul_left_comm M,←mul_div_assoc M]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (upper 0 (by decide)) ?_) ?_ <;> positivity
  simp [h]

omit upper in
theorem aggregate {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage}
    {b u r : ℕ} (o : Overlay b g) (hu : Width u) (hb : b<11) (hq : Fintype.card H ≤ 28)
    {tag : ℕ → ℕ → Bool} (ht : validTag o.count.k tag) :
    (∑ a : Frame g, a.selection b u o *
      ((16*(radix b:ℚ))^Fintype.card a.Rest / 16^Fintype.card H) *
      Frame.combo b (a.atoms (starts u b)) true
        (Mode.together o a tag (ordinaryPay b o.count.k r F) (extraPay b o.count.k F))) /
      (radix b:ℚ)^Fintype.card H =
    blockSum u b (Fintype.card H) o.count tag F r := by
  rw [sum_div,← combineBlock o tag F r hu hb hq ht]
  apply sum_congr rfl
  intro a _
  have nz : (0:ℚ) < radix b := by exact_mod_cast (Paths.limits b).1
  have k : Fintype.card a.Act = a.active.card := Fintype.card_coe _
  rw [a.cardEq,←k,pow_add,pow_add,mul_pow,mul_pow]
  field_simp

#print axioms linearOp
#print axioms linearXp
#print axioms aggregate
end

open Finset Contacts Paths
open scoped Classical
structure Terms where
  m : ℚ
  d : ℚ
  x : ℚ
  hm : 0 ≤ m
  hd : 0 ≤ d
  hx : 0 ≤ x

variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {u : ℕ}
  (p : X → Path) (key : X → Fin u) (v : Word44) (U : (H → X) → Terms)

def value (a : H → X) (b i : ℕ) :=
  balance (p ∘ a) v (U a).m (U a).d (U a).x b i
def firstPart (b : Fin 11) (i : ℕ) (a : H → X) (z : H → Fin (radix b.val)) :=
  primary (p ∘ a) v b i z (U a).m (U a).d (U a).x
def extraPart (b : Fin 11) (i : ℕ) (a : H → X) (z : H → Fin (radix b.val)) :=
  vacantDebit (p ∘ a) v b i z (U a).m (U a).d (U a).x

omit [DecidableEq X] in
theorem exactBill (a : H → X) (b : Fin 11) (i : ℕ) :
    value p v U a b.val i =
      (∑ z, (firstPart p v U b i a z + extraPart p v U b i a z)) /
        (radix b.val:ℚ)^Fintype.card H := by
  simp only [firstPart,extraPart,divideExpense]
  exact stripSplit b _

def Good (b : ℕ) (F : Next) := ∀ {g : H → Stage} (o : Overlay b g)
    (S : H → Finset X) (M : H → ℚ),
    (∀ j, History p key (fromRoute v) (S j) b (M j) (g j)) →
    ∀ i, i ≤ 65 →
    ∑ a ∈ Fintype.piFinset S, value p v U a b i ≤ (∏ j, M j)*F o.count i

def Step (H : Type) [Fintype H] (u b : ℕ) (F G : Next) :=
  ∀ {g : H → Stage} (o : Overlay b g) (i : ℕ), i ≤ 65 →
  ∃ tag, validTag o.count.k tag ∧ blockSum u b (Fintype.card H) o.count tag G i ≤ F o.count i

variable {p key v U}
theorem propagate (hu : Width u) (hw : ((fromRoute v).site 0).val < u)
    (hp : ∀ a, ((p a).site 0).val < u) (hq : Fintype.card H ≤ 28)
    (b : Fin 11) {F G : Next} (nz : ∀ s j, 0 ≤ G s j)
    (price : Step H u b.val F G) (futureGood : Good p key v U (b.val+1) G) :
    Good p key v U b.val F := by
  intro g o S M old i hi
  obtain ⟨tag,ht,cost⟩ := price o i hi
  have q := Mode.splitPhysical hu hw (fun _ x _ => hp x) b.isLt old o tag
    (firstPart p v U b i) (by
      intro a z
      rw [firstPart,primary];split
      · exact le_rfl
      exact debitPos _ _ _ _ _ (U a).hm (U a).hd (U a).hx)
    (ordinaryPay b.val o.count.k i G) (fun s h t n flags => opNonneg G nz _ _ _ s h t n flags)
  have aux (r : H → Run) (T : H → Finset X) (N : H → ℚ)
      (sub : ∀ j, T j ⊆ S j)
      (m : ∀ j, ∀ x ∈ T j, Models (p x) (fromRoute v) (4*b.val) (r j))
      (l : H → Stage) (o' : Overlay (b.val+1) l)
      (hist : ∀ j, History p key (fromRoute v) (T j) (b.val+1) (N j) (l j))
      (z : H → Fin (radix b.val)) (a : H → X) (ha : a ∈ Fintype.piFinset T) :
      firstPart p v U b i a z ≤ ordinaryPay b.val o.count.k i
        (fun _ => value p v U a (b.val+1)) o'.count (hit true r) (moving r).card
        (Frame.outcome b.val r z) (Frame.vacant r) ∧
      extraPart p v U b i a z ≤ extraPay b.val o.count.k
        (fun _ => value p v U a (b.val+1)) o'.count (moving r).card
        (Frame.outcome b.val r z) (Frame.vacant r) := by
    have e := Fintype.mem_piFinset.mp ha
    have t := fun j => m j (a j) (e j)
    have k := fun j => (old j).1 (a j) (sub j (e j))
    have endAt := liveCount (p ∘ a) (fromRoute v) o' (fun j => (hist j).1 (a j) (e j))
    exact ⟨payFirst (p ∘ a) v b i z o o'.count (U a).hm (U a).hd (U a).hx t k endAt,
      payExtra (p ∘ a) v b i z o o'.count (U a).hm (U a).hd (U a).hx t k endAt⟩
  have h := q (by
      intro r T N sub _ m l o' hist z
      exact (sum_le_sum (fun a ha => (aux r T N sub m l o' hist z a ha).1)).trans
        (linearOp (p:=fun a => value p v U a (b.val+1)) (futureGood o' T N hist) _ _ _ _ _ _ _))
    (extraPart p v U b i) (by
      intro a z
      rw [extraPart,vacantDebit];split
      · exact debitPos _ _ _ _ _ (U a).hm (U a).hd (U a).hx
      exact le_rfl)
    (extraPay b.val o.count.k G) (fun s t n flags => xpNonneg G nz _ _ s t n flags)
    (by
      intro r T N sub _ m l o' hist z
      exact (sum_le_sum (fun a ha => (aux r T N sub m l o' hist z a ha).2)).trans
        (linearXp (p:=fun a => value p v U a (b.val+1)) (futureGood o' T N hist) _ _ _ _ _))
  simp_rw [exactBill p v U _ b i]
  rw [←sum_div]
  refine (div_le_div_of_nonneg_right h (by positivity : (0:ℚ) ≤ (radix b.val:ℚ)^Fintype.card H)).trans ?_
  rw [mul_div_assoc,aggregate o hu b.isLt hq ht]
  exact mul_le_mul_of_nonneg_left cost (prod_nonneg fun j _ =>
    (Nat.cast_nonneg _).trans (totalHistory hu hw (old j)))


theorem allBlocks (hu : Width u) (hw : ((fromRoute v).site 0).val < u)
    (hp : ∀ a, ((p a).site 0).val < u) (hq : Fintype.card H ≤ 28)
    {F : ℕ → Next} (nz : ∀ b ≤ 11, ∀ s j, 0 ≤ F b s j)
    (price : ∀ b < 11, Step H u b (F b) (F (b+1))) (last : Good p key v U 11 (F 11))
    (b : ℕ) (hb : b ≤ 11) : Good p key v U b (F b) := by
  induction hb using Nat.decreasingInduction with
  | self => exact last
  | of_succ i h ih =>
    exact propagate hu hw hp hq ⟨i,h⟩ (nz _ h) (price i h) ih
#print axioms allBlocks
end
end Short2755.Primary.RootGame.Alias29.Reentry
