import Alias29ContactsPairUnit
import Alias29ContactsPairForward
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 11500
section
open Contacts Paths Finset
open scoped Classical
section
variable {H : Type} [Fintype H] [DecidableEq H] {b u : ℕ} {g : H → Status}
def off (b : ℕ) (g : H → Status) := univ \ atAge b g 0
structure Wide (b : ℕ) (g : H → Status) where
  A : Finset H
  B : Finset H
  small : B ⊆ A
  sub : A ⊆ off b g
  large : marked b g 2 ∪ marked b g 3 ⊆ A
  top : highest b g 2 ∪ highest b g 3 ⊆ B
  n : A.card = min 4 (off b g).card
  m : B.card = min 2 (off b g).card

theorem wideExist (h : Restrict b g) : Nonempty (Wide b g) := by
  have l (a : ℕ) (ha : a=2 ∨ a=3) : marked b g a ⊆ off b g := by
    intro j v
    have z := (mem_filter.mp (mem_filter.mp v).1).2
    exact mem_sdiff.mpr ⟨mem_univ _,fun r => by have := (mem_filter.mp r).2;omega⟩
  have m (a : ℕ) : highest b g a ⊆ marked b g a := by
    intro j v
    obtain ⟨y,z⟩ := mem_filter.mp v
    exact mem_filter.mpr ⟨y,by omega⟩
  have k (a : ℕ) (l : a<4) : (highest b g a).card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj i hi
    obtain ⟨p,y⟩ := mem_filter.mp hj
    obtain ⟨q,u⟩ := mem_filter.mp hi
    have := (mem_filter.mp p).2
    have := (mem_filter.mp q).2
    exact h.2 _ _ (by omega) (by omega) (by omega) (by omega)
  have c := union_subset (l 2 (by decide)) (l 3 (by decide))
  have f : (marked b g 2 ∪ marked b g 3).card ≤ 4 :=
    (card_union_le _ _).trans (Nat.add_le_add (smallMarks h 2 (by decide)) (smallMarks h 3 (by decide)))
  obtain ⟨A,x,y,z⟩ := exists_subsuperset_card_eq c (le_min f (card_le_card c)) (min_le_right _ _)
  have d := (union_subset_union (m 2) (m 3)).trans x
  have t : (highest b g 2 ∪ highest b g 3).card ≤ 2 :=
    (card_union_le _ _).trans (Nat.add_le_add (k 2 (by decide)) (k 3 (by decide)))
  obtain ⟨B,v,w,r⟩ := exists_subsuperset_card_eq d (le_min t (card_le_card (d.trans y))) (by omega)
  exact ⟨⟨A,B,w,y,x,v,z,r⟩⟩

namespace Wide
variable (p : Wide b g)
def rate (j : H) := if j∈p.B then 4 else if j∈p.A then 2 else if j∈off b g then 1 else 0

theorem entry (h : Restrict b g) (hu : Width u) (hb : b<11) (j : H) (d : Bool) :
    sideRate (g j) u b (some d)*2048 ≤ p.rate j := by
  have l := h.1 j
  obtain ⟨v,z⟩ := legalAge l
  let a := ageAt b (g j)
  have R : j ∈ atAge b g a := mem_filter.mpr ⟨mem_univ _,rfl⟩
  by_cases y : a=0
  · have f := v.mp y
    simp [sideRate,f]
  have m : j∈off b g := mem_sdiff.mpr ⟨mem_univ _,fun r => y (mem_filter.mp r).2⟩
  have r : 1 ≤ p.rate j := by unfold rate;split_ifs <;> omega
  have c : a=2 ∨ a=3 → badge (g j) ≤ p.rate j := by
    intro t
    have e : badge (g j)≠1 → j∈p.A := by
      intro e
      have e' : j∈marked b g a := mem_filter.mpr ⟨R,e⟩
      apply p.large; apply mem_union.mpr; rcases t with t|t <;> rw [t] at e' <;> simp [e']
    have f : badge (g j)=4 → j∈p.B := by
      intro f
      have f' : j∈highest b g a := mem_filter.mpr ⟨R,f⟩
      apply p.top; apply mem_union.mpr; rcases t with t|t <;> rw [t] at f' <;> simp [f']
    unfold rate;split_ifs <;> grind
  have s := tariffRate hu hb l (if d then 2 else 0)
  rw [sideRate,if_neg (mt v.mpr y)]
  apply le_trans (mul_le_mul_of_nonneg_right s (by norm_num))
  rw [tariff,if_neg y]
  split
  · have e := smallStart hu hb
    have f : (1:ℚ) ≤ p.rate j := by exact_mod_cast r
    linarith
  have x : enter (ageAt b (g j)) (if d then 2 else 0) (badge (g j)) ≤ 2*p.rate j := by
    change enter a _ _ ≤ _
    unfold enter;split_ifs <;> omega
  have x' := (Nat.cast_le (α:=ℚ)).mpr x
  norm_num at x'
  linarith
end Wide
#print axioms Wide.entry
end

variable {q b u : ℕ} {g : Fin q → Status} {w : Window}
def wideBlock (n E L : ℕ) :=
  let f := fun t => 1 + t*E + t*L
  f 1 ^ (n-min 4 n) * (f 2 ^ (min 4 n-min 2 n) * f 4 ^ min 2 n)
def wideBase (n : ℕ) := 1+wideBlock n 1 1
def wideCode (q n : ℕ) := wideBlock n (wideBase n) (wideBase n^(q+1))

theorem Wide.factor (p : Wide b g) (h : Fits b g w) (E L : ℕ) :
    (∏ j, (1+p.rate j*E+p.rate j*L)) = wideBlock (q-w.k) E L := by
  let f := fun t => 1+t*E+t*L
  let y := fun j => f (p.rate j)
  have l (j) (v : j∈univ \ off b g) : y j=1 := by
    have z := (mem_sdiff.mp v).2
    have n := mt (@p.sub j) z
    have r := mt (@p.small j) n
    simp [y,f,rate,n,r,z]
  have m (j) (v : j∈off b g \ p.A) : y j=f 1 := by
    obtain ⟨s,n⟩ := mem_sdiff.mp v
    have r := mt (@p.small j) n
    simp [y,rate,n,r,s]
  have d (j) (v : j∈p.A \ p.B) : y j=f 2 := by
    obtain ⟨s,n⟩ := mem_sdiff.mp v
    simp [y,rate,s,n]
  have z (j) (v : j∈p.B) : y j=f 4 := by simp [y,rate,v]
  have c : (off b g).card=q-w.k := by
    rw [off,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,h.k]
  change (∏ j,y j) = _
  rw [←prod_sdiff (subset_univ (off b g)),prod_congr rfl l,prod_const,one_pow,one_mul,
    ←prod_sdiff p.sub,prod_congr rfl m,prod_const,←prod_sdiff p.small,
    prod_congr rfl d,prod_const,prod_congr rfl z,prod_const,card_sdiff_of_subset p.sub,
    card_sdiff_of_subset p.small,p.n,p.m,c]
  rfl

theorem wideCapacity (h : Fits b g w) (hu : Width u) (hb : b<11) :
    Capacity g u b q (wideBase (q-w.k)) (wideCode q (q-w.k)) 2048 := by
  obtain ⟨p⟩ := wideExist h.reach
  refine ⟨by decide,(Fintype.card_fin q).le,fun j _ => p.rate j,?_,?_,?_⟩
  · intro j d
    exact_mod_cast p.entry h.reach hu hb j d
  · rw [wideBase,←p.factor h]
    simp
  exact p.factor h _ _
#print axioms wideCapacity
end

section
open Contacts Paths Finset
open scoped Classical
section
section
abbrev Pricing := ℕ → Bool → Bill

def active (blast b : ℕ) (wide : Bool) (w : Window) : Prop :=
  recent b w ∧ promote w=w ∧ (wide=true ∨ b=0 ∨ w.k<blast)

def route (blast burst : ℕ) (wide : Bool) (d k : ℕ) :=
  wide || decide (blast≤k) || decide (burst≤d)

def nextBill (blast burst : ℕ) (wide : Bool) (D : Bool → Bill) (d : ℕ) : Bill :=
  fun i j w => D (route blast burst wide d w.k) i j (promote w)

def dynamic (u b q s blast burst cut : ℕ) (wide : Bool) (D : Bool → Bill)
    (i j : Bool) (w : Window) (e l : ℕ) :=
  scheduleAt u b q s w i j (nextBill blast burst wide D (e+l)) cut e l

def branchBase (wide : Bool) (w : Window) (u b q : ℕ) :=
  if wide then wideBase (q-w.k) else capBase w u b q
def branchCode (wide : Bool) (w : Window) (u b q : ℕ) :=
  if wide then wideCode q (q-w.k) else capCode w u b q
def branchDen (wide : Bool) (u b : ℕ) := if wide then 2048 else den u b

theorem branchCapacity {q b u : ℕ} {g : Fin q → Status} {w : Window}
    (h : Fits b g w) (hu : Width u) (hb : b<11) (wide : Bool) :
    Capacity g u b q (branchBase wide w u b q) (branchCode wide w u b q) (branchDen wide u b) := by
  cases wide
  · have c := capacity h hu hb
    simp only [Fintype.card_fin] at c
    exact c
  exact wideCapacity h hu hb

structure Roll (u q s blast burst cut : ℕ) (B : Pricing) : Prop where
  guard : ∀ wide i j w, validState w q → active blast 11 wide w →
    totalInt w q i j * (s:ℤ) ≤ (B 11 wide i j w:ℤ)*totalDen q
  step : ∀ b, b<11 → ∀ wide i j w, validState w q → active blast b wide w →
    row q (branchBase wide w u b q) (branchCode wide w u b q) (branchDen wide u b)
      (dynamic u b q s blast burst cut wide (B (b+1)) i j w) ≤ bill s (B b wide) i j w

variable {u q s blast burst cut : ℕ} {B : Pricing}
theorem Roll.bound (h : Roll u q s blast burst cut B) (hs : 0<s) (hu : Width u)
    (n : ℕ) (l : n≤11) (i j : Bool) (g : Fin q → Status) (w : Window)
    (t : Fits (11-n) g w) (wide : Bool) (a : active blast (11-n) wide w) :
    expected u defer finalFee n i j g ≤ bill s (B (11-n) wide) i j w := by
  induction n generalizing i j g w wide with
  | zero =>
    rw [expectedZero]
    have z := terminalBound t i j
    rw [Fintype.card_fin] at z
    exact z.trans (terminalQuote _ _ (validFits t) i j s _ hs (h.guard wide i j w (validFits t) a))
  | succ n ih =>
    let b := 11-(n+1)
    have hb : b<11 := by unfold b;omega
    have c := branchCapacity t hu hb wide
    rw [expectedSucc u defer finalFee n (by omega)]
    apply le_trans _ (h.step b hb wide i j w (validFits t) a)
    refine stepBound q _ _ _ _ g u b (expected u defer finalFee n) i j c ?_ ?_
    · intro p v
      let D := nextBill blast burst wide (B (b+1)) (load p false + load p true)
      have m := maxLoad t v
      have r : populationSize w.k (load p) ≤ Fintype.card (Fin q) := by
        rw [Fintype.card_fin,populationSize];omega
      apply le_trans (b:=avg (fun x => oriented g u b x (bill s D) w i j p))
      · apply avgMono
        intro x
        apply compressExact t x i j p v
        intro i' j' g' k z W H
        have r' : active blast (b+1) (route blast burst wide (load p false+load p true) W.k)
            (promote W) := by
          refine ⟨recent_next a.1,promote_twice W,?_⟩
          by_cases y : blast ≤ W.k
          · left;simp [route,y]
          exact Or.inr (Or.inr (Nat.lt_of_not_ge y))
        have hp := H.promoteFits
        change Fits (b+1) _ _ at hp
        unfold bill D nextBill
        rw [show b+1=11-n by unfold b;omega] at hp r' ⊢
        exact ih (by omega) i' j' g' _ hp _ r'
      rw [sharedEq v t r,Fintype.card_fin,dynamic,scheduleAt,if_pos m]
      have z : lanes (load p false) (load p true)=load p := by funext x;cases x <;> rfl
      rw [z]
      exact invoiceUpper _ _ _ _ _ _ _ _ _ _
    intro e l
    unfold dynamic scheduleAt
    split
    · exact div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    exact le_rfl
#print axioms Roll.bound
end

variable {u q s blast burst cut : ℕ} {B : Pricing}
theorem Roll.scalar (hu : Width u) (hs : 0<s) (h : Roll u q s blast burst cut B) (seen : Bool) :
    normalized u seen (exactFee u (H:=Fin q)) ≤ starting u q seen (bill s (B 0 false)) := by
  let F := bill s (B 0 false)
  let f (k : ℕ) := ((u-1:ℕ):ℚ)^(q-k) * F false seen (origin k)
  have z : starting u q seen F = (∑ K : Finset (Fin q), f K.card) / (u:ℚ)^q := by
    rw [←powerset_univ,sum_powerset_apply_card]
    simp [starting,f,nsmul_eq_mul]
  rw [normalized,z,Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  simp only [Fintype.card_fin,f]
  have a : active blast 0 false (origin K.card) := by
    exact ⟨⟨fun _ => rfl,fun _ => rfl, fun _ => rfl⟩,rfl,Or.inr (Or.inl rfl)⟩
  exact mul_le_mul_of_nonneg_left (h.bound hs hu 11 le_rfl _ _ _ _ (rootFits K) false a) (by positivity)

theorem Roll.check (k : Fin 3) (seen : Bool) (h : Roll (Event.width k) q (2^192) blast burst cut B)
    (p : firstSum (Event.width k) q seen (B 0 false) ≤ proposed k.val q * (Event.width k)^q) :
    Checked k q seen := by
  have t := exactProof (H:=Fin q) (Event.width k)
  refine ⟨exactFee _,⟨fun _ _ _ _ => t.zero ..,fun _ l _ _ _ _ => t.step _ l _ _ _⟩,
    (h.scalar (widthOK k) (by positivity) seen).trans ?_⟩
  have y : 0 < Event.width k := by
    have z := widthOK k
    rcases z with z|z|z <;> omega
  have e : starting (Event.width k) q seen (bill (2^192) (B 0 false)) =
      (firstSum (Event.width k) q seen (B 0 false):ℚ) / (Event.width k:ℚ)^q / (2:ℚ)^192 := by
    simp only [starting,firstSum,bill,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,sum_div]
    apply sum_congr rfl
    intro l _
    ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast p
#print axioms Roll.check
end

def flat (D : Bool → Bill) := ∀ i j w, D true i j w = D true i j (origin w.k)
variable {D : Bool → Bill} (f : flat D)
include f

theorem nextFlat (blast burst d : ℕ) (i j : Bool) (w : Window) :
    nextBill blast burst true D d i j w = D true i j (origin w.k) := by
  rw [nextBill,show route blast burst true d w.k=true by rfl,f]
  rfl

theorem broadTotal (u b q blast burst d : ℕ) (i j : Bool) (w : Window)
    (n : Bool → ℕ) (coarse : Bool) :
    subtotal u b q w i j n (nextBill blast burst true D d) coarse =
      subtotal u b q (origin w.k) i j n (nextBill blast burst true D d) coarse := by
  simp only [subtotal,nextFlat f,advanceWindow,origin]

theorem broadDynamic (u b q s blast burst cut : ℕ) (i j : Bool) (w : Window) (e l : ℕ) :
    dynamic u b q s blast burst cut true D i j w e l ≤
      dynamic u b q s blast burst cut true D i j (origin w.k) e l := by
  unfold dynamic scheduleAt
  rw [broadTotal f]
  change (if w.k+w.x+e+l ≤ q then _ else 0) ≤
    (if w.k+0+e+l ≤ q then _ else 0)
  split_ifs
  · exact le_rfl
  · omega
  · exact div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  exact le_rfl

theorem broadRow (u b q s blast burst cut : ℕ) (i j : Bool) (w : Window) :
    row q (branchBase true w u b q) (branchCode true w u b q) (branchDen true u b)
      (dynamic u b q s blast burst cut true D i j w) ≤
    row q (wideBase (q-w.k)) (wideCode q (q-w.k)) 2048
      (dynamic u b q s blast burst cut true D i j (origin w.k)) := by
  apply sum_le_sum
  intro n _
  exact mul_le_mul_of_nonneg_left (broadDynamic f _ _ _ _ _ _ _ _ _ _ _ _)
    (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
#print axioms broadRow
end

section
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
section
variable (u b q s D R Z : ℕ) (w : Window) (i j : Bool) (B : ℕ → Bill) (cut : ℕ)
def fusedSub (e l : ℕ) :=
  if w.k+w.x+e+l ≤ q then
    subtotal u b q w i j (lanes e l) (B (e+l)) (decide (cut≤w.k+e+l)) *
      D^(q-(e+l)) * (16*radix b)^(q-(w.k+e+l))
  else 0
def fusedRow :=
  ∑ n ∈ range ((q+1)^2), unpack R Z n *
    fusedSub u b q D w i j B cut (n%(q+1)) (n/(q+1))
def fusedDen := D^q * costUnit b q

theorem fusedOne (hd : 0<D) (e l a : ℕ) :
    (a:ℚ)/(D:ℚ)^(e+l) * scheduleAt u b q s w i j (B (e+l)) cut e l =
      ((a * fusedSub u b q D w i j B cut e l:ℕ):ℚ) / fusedDen b q D / s := by
  unfold scheduleAt fusedSub
  split
  · rename_i h
    have x := (limits b).1
    have hy : (D:ℚ)^q = (D:ℚ)^(q-(e+l))*(D:ℚ)^(e+l) := by
      rw [←pow_add,Nat.sub_add_cancel (by omega)]
    have hz : (16*(radix b:ℚ))^(q+1) =
        (16*(radix b:ℚ))^(q-(w.k+e+l))*(16*(radix b:ℚ))^(w.k+e+l+1) := by
      rw [←pow_add,show q-(w.k+e+l)+(w.k+e+l+1)=q+1 by omega]
    simp only [fusedDen,costUnit,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hy,hz]
    by_cases z : s=0
    · simp [z]
    field_simp
  simp

theorem fusedRatio (hd : 0<D) :
    row q R Z D (fun e l => scheduleAt u b q s w i j (B (e+l)) cut e l) =
      (fusedRow u b q D R Z w i j B cut:ℚ) / fusedDen b q D / s := by
  simp only [row,fusedRow,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro n _
  exact fusedOne u b q s D w i j B cut hd _ _ _
theorem fusedLe (hd : 0<D) (c : ℕ) (h : fusedRow u b q D R Z w i j B cut ≤ c * fusedDen b q D) :
    row q R Z D (fun e l => scheduleAt u b q s w i j (B (e+l)) cut e l) ≤ (c:ℚ)/s := by
  rw [fusedRatio u b q s D R Z w i j B cut hd]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have y := (limits b).1
  have z : 0 < fusedDen b q D := by unfold fusedDen costUnit; positivity
  rw [div_le_iff₀ (by exact_mod_cast z : 0 < (fusedDen b q D:ℚ))]
  exact_mod_cast h
#print axioms fusedLe
end
end

open Contacts Paths Finset
open scoped Classical
structure Compact (u q s blast burst cut : ℕ) (B : Pricing) : Prop where
  flatB : ∀ b, b≤11 → flat (B b)
  guard : ∀ wide i j w, validState w q → active blast 11 wide w →
    totalInt w q i j * (s:ℤ) ≤ (B 11 wide i j w:ℤ)*totalDen q
  localRows : ∀ b, b<11 → ∀ i j w, validState w q → active blast b false w →
    fusedRow u b q (den u b) (capBase w u b q) (capCode w u b q) w i j
      (nextBill blast burst false (B (b+1))) cut ≤ B b false i j w * fusedDen b q (den u b)
  broadRows : ∀ b, b<11 → ∀ i j k, k≤q →
    fusedRow u b q 2048 (wideBase (q-k)) (wideCode q (q-k)) (origin k) i j
      (nextBill blast burst true (B (b+1))) cut ≤ B b true i j (origin k) * fusedDen b q 2048

variable {u q s blast burst cut : ℕ} {B : Pricing}

theorem Compact.roll (h : Compact u q s blast burst cut B) (hu : Width u) :
    Roll u q s blast burst cut B := by
  refine ⟨h.guard,?_⟩
  intro b hb wide i j w v a
  cases wide
  · exact fusedLe u b q s _ _ _ w i j _ cut (validUnit hu hb).1 _ (h.localRows b hb i j w v a)
  apply le_trans (broadRow (h.flatB (b+1) hb) u b q s blast burst cut i j w)
  rw [bill,h.flatB b hb.le i j w]
  have k : w.k ≤ q := by have := v.2.2.2;omega
  exact fusedLe u b q s 2048 _ _ (origin w.k) i j _ cut (by decide) _
    (h.broadRows b hb i j w.k k)

theorem Compact.finish (k : Fin 3) (seen : Bool)
    (h : Compact (Event.width k) q (2^192) blast burst cut B)
    (p : firstSum (Event.width k) q seen (B 0 false) ≤ proposed k.val q * (Event.width k)^q) :
    Checked k q seen := (h.roll (widthOK k)).check k seen p
#print axioms Compact.finish
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
