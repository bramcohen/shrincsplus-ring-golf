import Uniform2754OutsideTripleReturnSparse
import Uniform2754OutsideTripleReturnBoxes
import Uniform2754OutsideTriplePhysicalDelay

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Returns
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Finset Contacts Cover Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {n : ℕ} {j : ℕ} {k : Fin 3} {r : Ticket} {v : Names n} {a : Bucket n}
  {b : Bool} {x : Draw} {i : Fin 3}

private theorem set_exists {X : Type} [Fintype X] (P : X → Prop) :
    ∃ S : Finset X, ∀ x, x ∈ S ↔ P x :=
  ⟨univ.filter P,fun _ => by simp⟩

def supportOf {X : Type} [Fintype X] (P : X → Prop) := (set_exists P).choose

theorem support_iff {X : Type} [Fintype X] {P : X → Prop} {t : X} :
    t ∈ supportOf P ↔ P t := (set_exists P).choose_spec t

def base (j : ℕ) (k : Fin 3) (v : Names n) (a : Bucket n) (r : Ticket) (b : Bool)
    (i : Fin 3) : Finset Ticket :=
  supportOf fun t => ∃ x : Draw, hits j k v a r x ∧ Physical.bit j k r v.1 x = b ∧ x i = t

theorem in_base (h : hits j k v a r x) (e : Physical.bit j k r v.1 x = b) (i : Fin 3) :
    x i ∈ base j k v a r b i := support_iff.mpr ⟨x,h,e,rfl⟩

theorem base_loc {t : Ticket} (ht : t ∈ base j k v a r b i) :
    (firstFrame k r j).atSite (level (far v.1) (near v.1) i)
      ((Event.path k t).site (arrival j v.1 i)) (startSite (near v.1) b.toNat i) := by
  obtain ⟨x,h,e,rfl⟩ := support_iff.mp ht
  have l := Physical.namedStart (a:=replace v a x) h i
  simpa only [at_name,e] using l

theorem near_loc {t : Ticket} (ht : t ∈ base j k v a r b 2) :
    (firstFrame k r j).atSite (near v.1)
      ((Event.path k t).site (j+1+near v.1)) (1024+size (near v.1)) ∧
    (Event.path k t).dir (j+1+near v.1) = (firstFrame k r j).turnBit b := by
  obtain ⟨x,h,rfl,rfl⟩ := support_iff.mp ht
  constructor
  · have z : (firstFrame k r j).atSite (near v.1)
        ((Event.path k (replace v a x (v.2 2))).site (j+1+near v.1)) (1024+size (near v.1)) :=
      h.2.2.2.2.2
    rwa [at_name] at z
  exact (unturn ..).symm

theorem inward {t : Ticket} (ht : t ∈ base j k v a r true 2)
    {y : Site} (hy : (firstFrame k r j).atSite (near v.1) y (size (near v.1))) :
    (Event.path k t).site (j+1+near v.1+1) = step y ((firstFrame k r j).turnBit false) := by
  rw [Path.follows,(near_loc ht).2]
  exact sharedNear (near_loc ht).1 hy

def opening (j : ℕ) (k : Fin 3) (s i : Fin 3) :=
  if i=2 then siteBudget k (j+1+near s)/2 else siteBudget k (arrival j s i)

theorem base_sparse (small : j ≤ 27) (i : Fin 3) :
    Sparse (Event.path k) blank (base j k v a r b i) (arrival j v.1 i) (opening j k v.1 i) := by
  have hn := (shapes v.1).2.1
  have hf := (shapes v.1).1
  unfold opening
  split
  · rename_i h
    subst i
    change Sparse _ _ _ (j+1+(near v.1+1)) _
    rw [←Nat.add_assoc]
    refine half_child (b:=(firstFrame k r j).turnBit b) ?_ (Subset.refl _) (by omega)
      (fun _ ht => (near_loc ht).2)
    exact ticket_site k (by omega) _ (fun _ ht _ hu => determined (near_loc ht).1 (near_loc hu).1)
  refine ticket_site k ?_ _ (fun _ ht _ hu => determined (base_loc ht) (base_loc hu))
  unfold arrival
  fin_cases i
  · exact show j+1+far v.1 ≤ 44 by omega
  · exact show j+1+1 ≤ 44 by omega
  exact show j+1+(near v.1+1) ≤ 44 by omega

def actualCarrier (j : ℕ) (k : Fin 3) (v : Names n) (a : Bucket n) (r : Ticket)
    (b : Bool) (small : j ≤ 27) : Carrier (Event.path k) k r j v.1 where
  bit := b
  S := base j k v a r b
  M := opening j k v.1
  old := base_sparse small
  loc := fun _ _ ht => base_loc ht

#print axioms actualCarrier
#print axioms inward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Returns

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Returns
open Finset Contacts Cover Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 9000

variable {k : Fin 3} {j : ℕ} {r x y : Ticket} {d e : ℕ}

def leg (j : ℕ) (k : Fin 3) (x : Ticket) (d : ℕ) : Partial.Pin :=
  (j+1+d,(Event.path k x).site (j+1+d))

def trace (j : ℕ) (k : Fin 3) (r x : Ticket) : ℕ → ℕ → List Partial.Pin
  | _,0 => []
  | d,u+1 =>
    let more := trace j k r x (d+1) u
    if Physical.Eligible j k r x d then leg j k x d :: more else more

theorem trace_valid {t : ℕ} (ht : t ≤ j+1+d) (u : ℕ) :
    Partial.valid t (trace j k r x d u) := by
  induction u generalizing d t with
  | zero => exact True.intro
  | succ u ih =>
    rw [trace]
    split
    · rename_i h
      exact ⟨ht,h.2.1,ih (d:=d+1) (t:=j+1+d) (by omega)⟩
    exact ih (by omega)

theorem trace_mem (u : ℕ) (p : Partial.Pin) :
    p ∈ trace j k r x d u ↔
      ∃ e, d ≤ e ∧ e < d+u ∧ Physical.Eligible j k r x e ∧ p = leg j k x e := by
  induction u generalizing d with
  | zero => simp [trace]; omega
  | succ u ih =>
    rw [trace]
    by_cases h : Physical.Eligible j k r x d
    · rw [if_pos h,List.mem_cons,ih]
      constructor
      · rintro (v|⟨e,l,g,z,m⟩)
        · exact ⟨d,le_rfl,by omega,h,v⟩
        exact ⟨e,by omega,by omega,z,m⟩
      rintro ⟨e,l,g,z,m⟩
      rcases l.eq_or_lt with rfl|l
      · exact Or.inl m
      exact Or.inr ⟨e,l,by omega,z,m⟩
    rw [if_neg h,ih]
    constructor
    · rintro ⟨e,l,g,z,m⟩
      exact ⟨e,by omega,by omega,z,m⟩
    rintro ⟨e,l,g,z,m⟩
    have : e ≠ d := by rintro rfl; contradiction
    exact ⟨e,by omega,by omega,z,m⟩

theorem trace_visits (u : ℕ) :
    Partial.visits (Event.path k x) (trace j k r x d u) := by
  intro p hp
  obtain ⟨e,_,_,_,rfl⟩ := (trace_mem u p).mp hp
  rfl

def after (j : ℕ) (k : Fin 3) (r x : Ticket) (d : ℕ) :=
  trace j k r x (d+1) 45

theorem after_valid : Partial.valid (j+1+d) (after j k r x d) := trace_valid (by omega) _

theorem after_all (hd : d < e) (h : Physical.Eligible j k r x e) :
    leg j k x e ∈ after j k r x d := by
  have := h.2.1
  exact (trace_mem ..).mpr ⟨e,hd,by omega,h,rfl⟩

def history (j : ℕ) (k : Fin 3) (r x : Ticket) : Option (Partial.Pin × List Partial.Pin) :=
  (Physical.firstAge j k r x).map (fun d => (leg j k x d,after j k r x d))

theorem same_history (h : history j k r y = history j k r x) (hx : Physical.First j k r x d) :
    Physical.First j k r y d ∧
    (Event.path k y).site (j+1+d) = (Event.path k x).site (j+1+d) ∧
    after j k r y d = after j k r x d := by
  unfold history at h
  rw [Physical.firstAge_some.mpr hx] at h
  cases e : Physical.firstAge j k r y with
  | none => simp [e] at h
  | some b =>
    simp only [e,Option.map_some,Option.some.injEq,Prod.mk.injEq,leg] at h
    have : b = d := Nat.add_left_cancel h.1.1
    subst b
    exact ⟨Physical.firstAge_some.mp e,h.1.2,h.2⟩

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

theorem separation {a w : Path} {u t : ℕ} (h : Demand a w t) (q : Demand a w u)
    (lt : t < u) : t+9 ≤ u := by
  by_contra! short
  obtain ⟨z,lo,hi,at0⟩ := demandFar h
  have at1 := gapStep (unitTape a) w at0
  let g : ℤ := 2*z-1+(a.dir t).toNat-(w.dir t).toNat
  have e : Geometry.same g (((a.site (t+1)).val:ℤ)-(w.site (t+1)).val) := by
    change Geometry.same (2*(1024+z)+(a.dir t).toNat-(w.dir t).toNat)
      (((a.site (t+1)).val:ℤ)-(w.site (t+1)).val) at at1
    unfold Geometry.same at at1 ⊢
    unfold g
    omega
  have h₀ : (a.dir t).toNat ≤ 1 := by cases a.dir t <;> decide
  have h₁ : (w.dir t).toNat ≤ 1 := by cases w.dir t <;> decide
  have lg : -4 ≤ g := by unfold g;omega
  have ug : g ≤ 4 := by unfold g;omega
  let n := u-(t+1)
  have span : t+1+n = u := by unfold n;omega
  have b := physicalGap (unitTape a) w (t+1) n () e
  rw [span] at b
  obtain ⟨y,py,l,r,_⟩ := gapBound (m:=4) b lg ug
  have small := size_mono (show n ≤ 7 by omega)
  change _ ≤ 128 at small
  exact closeNotFar _ _ ⟨y,by omega,by omega,py⟩ (show (1022:ℤ) ≤ 1022 by decide) (demandFar q)

theorem trace_size {t : ℕ} (h : Physical.Eligible j k r x t) (ht : t < d) (u : ℕ) :
    j+1+t+9*(trace j k r x d u).length ≤ 44 := by
  induction u generalizing t d with
  | zero => simpa [trace] using h.2.1
  | succ u ih =>
    rw [trace]
    split
    · rename_i here
      have gap := separation h.2.2 here.2.2 (by omega)
      have v := ih (d:=d+1) here (by omega)
      rw [List.length_cons]
      omega
    exact ih h (by omega)

theorem max_tail {n : ℕ} {v : Names n} {a : Bucket n} {i : Fin 3}
    (h : pins j k a r v) (f : Physical.First j k r (a (v.2 i)) d) :
    (after j k r (a (v.2 i)) d).length ≤ 3 := by
  have z := (Physical.delay (i:=i) h f.1).1
  have q := trace_size (d:=d+1) f.1 (by omega) 45
  unfold after
  omega

#print axioms separation
#print axioms max_tail
#print axioms same_history
#print axioms after_all
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Returns

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Returns
open Finset Contacts Cover Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7000

variable {k : Fin 3} {j : ℕ} {r : Ticket} {s : Fin 3}
    {A : Carrier (Event.path k) k r j s}
    {x : Draw} {i l m : Fin 3}

def chosen (A : Carrier (Event.path k) k r j s) (t : Ticket) : Option (Physical.Route A) :=
  if e : ∃ d, Physical.First j k r t d then
    some (Physical.route A e.choose_spec.head (after j k r t e.choose) after_valid)
  else Option.none

theorem chosen_keeps {t u : Ticket} (q : Physical.Route A) (e : chosen A t = some q)
    (base : u ∈ A.S i) (hist : history j k r u = history j k r t) : u ∈ q.W i := by
  unfold chosen at e
  split at e
  · rename_i a
    have f : Physical.First j k r t a.choose := a.choose_spec
    obtain ⟨age,site,tail⟩ := same_history hist f
    cases Option.some.inj e
    apply mem_filter.mpr
    refine ⟨base,age,site,?_⟩
    rw [←tail]
    exact trace_visits _
  contradiction

theorem accept_one {q : Physical.Route A} (base : ∀ h, x h ∈ A.S h) (hx : x i ∈ q.W i) :
    (one q).accepts x := by
  refine ⟨i,?_⟩
  intro h
  change x h ∈ if h=i then q.W h else A.S h
  split
  · subst h; exact hx
  exact base h

theorem accept_two {q t : Physical.Route A} (base : ∀ h, x h ∈ A.S h) (il : i ≠ l)
    (hx : x i ∈ q.W i) (hy : x l ∈ t.W l) : (two q t).accepts x := by
  refine ⟨i,l,?_⟩
  change (if i ≠ l then rect (fun h => if h=i then q.W h else if h=l then t.W h else A.S h)
    else Packet.empty).accepts x
  rw [if_pos il]
  intro h
  change x h ∈ if h=i then q.W h else if h=l then t.W h else A.S h
  split
  · subst h; exact hx
  split
  · subst h; exact hy
  exact base h

theorem accept_three {q t u : Physical.Route A} (base : ∀ h, x h ∈ A.S h)
    (il : i ≠ l) (lm : l ≠ m) (im : i ≠ m)
    (hx : x i ∈ q.W i) (hy : x l ∈ t.W l) (hz : x m ∈ u.W m) :
    (three q t u).accepts x := by
  refine ⟨i,l,m,?_⟩
  change (if i ≠ l ∧ l ≠ m ∧ i ≠ m then rect (fun h =>
    if h=i then q.W h else if h=l then t.W h else if h=m then u.W h else A.S h)
    else Packet.empty).accepts x
  rw [if_pos (show i ≠ l ∧ l ≠ m ∧ i ≠ m from ⟨il,lm,im⟩)]
  intro h
  change x h ∈ if h=i then q.W h else if h=l then t.W h else if h=m then u.W h else A.S h
  split
  · subst h; exact hx
  split
  · subst h; exact hy
  split
  · subst h; exact hz
  exact base h

def assemble (A : Carrier (Event.path k) k r j s) :
    Option (Physical.Route A) → Option (Physical.Route A) → Option (Physical.Route A) → Packet
  | none,none,none => zeroPacket A
  | some a,none,none | none,some a,none | none,none,some a => one a
  | some a,some b,none | some a,none,some b | none,some a,some b => two a b
  | some a,some b,some c => three a b c

def quote (A : Carrier (Event.path k) k r j s) (z : Draw) :=
  assemble A (chosen A (z 0)) (chosen A (z 1)) (chosen A (z 2))

theorem quote_covers (z : Draw) (f : Equiv.Perm (Fin 3)) (base : ∀ h, x h ∈ A.S h)
    (hh : ∀ i, history j k r (x (f i)) = history j k r (z i)) :
    (quote A z).accepts x := by
  have keep (i : Fin 3) (q : Physical.Route A) (e : chosen A (z i) = some q) :=
    chosen_keeps q e (base (f i)) (hh i)
  have il : f 0 ≠ f 1 := f.injective.ne (by decide)
  have lm : f 1 ≠ f 2 := f.injective.ne (by decide)
  have im : f 0 ≠ f 2 := f.injective.ne (by decide)
  unfold quote
  cases a : chosen A (z 0) <;> cases b : chosen A (z 1) <;> cases c : chosen A (z 2)
  · exact base
  · exact accept_one base (keep 2 _ c)
  · exact accept_one base (keep 1 _ b)
  · exact accept_two base lm (keep 1 _ b) (keep 2 _ c)
  · exact accept_one base (keep 0 _ a)
  · exact accept_two base im (keep 0 _ a) (keep 2 _ c)
  · exact accept_two base il (keep 0 _ a) (keep 1 _ b)
  exact accept_three base il lm im (keep 0 _ a) (keep 1 _ b) (keep 2 _ c)

#print axioms quote_covers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Returns

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Returns
open Finset Contacts Cover Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 8000

variable {n : ℕ} (j : ℕ) (k : Fin 3) (v : Names n) (a : Bucket n) (r : Ticket)

abbrev Hit := {x : Draw // hits j k v a r x}

def grouped : Setoid (Hit j k v a r) where
  r x y := Physical.bit j k r v.1 x.val = Physical.bit j k r v.1 y.val ∧
    ∃ f : Equiv.Perm (Fin 3), ∀ i, history j k r (x.val (f i)) = history j k r (y.val i)
  iseqv := by
    refine ⟨fun _ => ⟨rfl,Equiv.refl _,fun _ => rfl⟩,?_,?_⟩
    · rintro x y ⟨e,f,h⟩
      exact ⟨e.symm,f.symm,fun i => by simpa only [Equiv.apply_symm_apply] using (h (f.symm i)).symm⟩
    rintro x y z ⟨b,f,h⟩ ⟨c,g,u⟩
    exact ⟨b.trans c,g.trans f,fun i => (h (g i)).trans (u i)⟩

abbrev Lane := Quotient (grouped j k v a r)
instance : Fintype (Lane j k v a r) := Fintype.ofFinite _

def laneCarrier (small : j ≤ 27) (z : Lane j k v a r) :=
  actualCarrier j k v a r (Physical.bit j k r v.1 z.out.val) small

def laneQuote (small : j ≤ 27) (z : Lane j k v a r) :=
  quote (laneCarrier j k v a r small z) z.out.val

theorem in_quote (small : j ≤ 27) (x : Hit j k v a r) (z : Lane j k v a r)
    (hx : Quotient.mk (grouped j k v a r) x = z) :
    (laneQuote j k v a r small z).accepts x.val := by
  have e := Quotient.exact (hx.trans (Quotient.out_eq z).symm)
  obtain ⟨b,f,h⟩ := e
  exact quote_covers z.out.val f (fun i => in_base x.property b i) h

def projection (z : Lane j k v a r) (i : Fin 3) :=
  supportOf fun t : Ticket =>
    ∃ x : Hit j k v a r, Quotient.mk (grouped j k v a r) x = z ∧ x.val i = t

def Packet.both (A B : Packet) : Packet where
  accepts x := A.accepts x ∧ B.accepts x
  cost := min A.cost B.cost
  bounded := le_min (covered A (fun _ h => h.1)) (covered B (fun _ h => h.2))

def lanes (small : j ≤ 27) : Packet :=
  Packet.merge fun z : Lane j k v a r =>
    (laneQuote j k v a r small z).both (rect (projection j k v a r z))

theorem in_lanes (small : j ≤ 27) (x : Draw) (hx : hits j k v a r x) :
    (lanes j k v a r small).accepts x := by
  let h : Hit j k v a r := ⟨x,hx⟩
  let z := Quotient.mk (grouped j k v a r) h
  refine ⟨z,in_quote j k v a r small h z rfl,?_⟩
  exact fun i => support_iff.mpr ⟨h,rfl,rfl⟩

def returnBill (small : j ≤ 27) : ℚ :=
  charge k (fun a : Bucket n => fun r => (lanes j k v a r small).cost)

theorem pin_price (small : j ≤ 27) : pinCost j k v ≤ returnBill j k v small :=
  pin_covered j k v (fun a r => lanes j k v a r small) (fun a r => in_lanes j k v a r small)

theorem shape_price (small : j ≤ 27) (g : Fin 3 ↪ Fin n) :
    occurrenceCost (shape j 3) k n ≤
    n.descFactorial 3 * ∑ s : Fin 3, returnBill j k (s,g) small := by
  exact (fixedThree j k g).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun s _ => pin_price j k (s,g) small)) (Nat.cast_nonneg _))

def rate (l : Fin 44) : Rates := fun width u =>
  if h : 3 ≤ u.val+1 then
    if t : inRange l then
      ((u.val+1).descFactorial 3 : ℚ) *
        ∑ shape : Fin 3, returnBill l.val width (shape,firstThree h) t.2
    else 0
  else 0

theorem ordered_bound (l : Fin 44) : tableCost (ordered l) ≤ tableCost (rate l) := by
  apply tableMono
  intro width u
  unfold ordered rate
  by_cases h : 3 ≤ u.val+1
  · rw [dif_pos h,dif_pos h]
    by_cases t : inRange l
    · rw [if_pos t,dif_pos t]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun shape _ =>
        pin_price l.val width (shape,firstThree h) t.2) (Nat.cast_nonneg _)
    rw [if_neg t,dif_neg t]
  rw [dif_neg h,dif_neg h]

theorem total_bound : totalOrdered ≤ ∑ l : Fin 44, tableCost (rate l) :=
  sum_le_sum (fun l _ => ordered_bound l)

#print axioms total_bound
#print axioms pin_price
#print axioms shape_price
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Returns

