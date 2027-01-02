import Uniform2754OrdinaryHistoryProbeRank
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
section
set_option maxHeartbeats 300000
section
set_option maxHeartbeats 240000
section
section
variable {n : ℕ}

abbrev Roster (n : ℕ) := Bucket n × Ticket
abbrev Panel (n : ℕ) (i : Fin 11) := (Fin n → Fin (radix i.val)) × Fin (radix i.val)
abbrev Panels (n : ℕ) := ∀ i : Fin 11,Panel n i

def panelRead (a : Roster n) : Panels n :=
  fun i => (fun h => (Paths.splitRanks (a.1 h).2).1 i,(Paths.splitRanks a.2.2).1 i)
def panelSet (a : Roster n) (w : Panels n) : Roster n :=
  (fun h => reticket (a.1 h) (fun i => (w i).1 h),reticket a.2 (fun i => (w i).2))

theorem swapPanels (a : Roster n) (w : Panels n) :
    (panelSet (panelSet a w) (panelRead a),panelRead (panelSet a w)) = (a,w) := by
  apply Prod.ext
  · simp only [panelSet,panelRead,reticket,Equiv.apply_symm_apply,Prod.mk.eta,Equiv.symm_apply_apply]
  funext i
  simp only [panelRead,panelSet,reticket,Equiv.apply_symm_apply,Prod.mk.eta]

def switchPanels (n : ℕ) : Roster n × Panels n ≃ Roster n × Panels n where
  toFun x := (panelSet x.1 x.2,panelRead x.1)
  invFun x := (panelSet x.1 x.2,panelRead x.1)
  left_inv x := swapPanels x.1 x.2
  right_inv x := swapPanels x.1 x.2

theorem panelAverage (F : Roster n → ℚ) :
    avg F = avg fun a => avg fun w => F (panelSet a w) := by
  have e := avgCongr (switchPanels n) (fun z => F z.1)
  have : Nonempty (Panels n) :=
    ⟨fun i => (fun _ => ⟨0,(Paths.limits i.val).1⟩,⟨0,(Paths.limits i.val).1⟩)⟩
  rw [avgProd (A:=Roster n) (B:=Panels n),avgProd (A:=Roster n) (B:=Panels n)] at e
  simp_rw [avgConst] at e
  exact e

theorem panelProduct (F : ∀ i,Panel n i → ℚ) :
    (avg fun w : Panels n => ∏ i,F i (w i)) = ∏ i,avg (F i) := by
  unfold avg
  rw [prod_div_distrib,Fintype.prod_sum F]
  simp only [Panels,Fintype.card_pi,Nat.cast_prod]
end

variable {n : ℕ} (k : Fin 3) (j : ℕ) (a : Roster n)
def inherited (t : ℕ) :=
  Visited (Event.tapes k a.1) (t+1) (Sibling (Event.path k a.2) t) ∨
    if t ≤ j then Immediate (Event.tapes k a.1) (Event.path k a.2) t else
      Contacts.Joined (Event.tapes k a.1) (45-t) (t+1) (Sibling (Event.path k a.2) t)

def sentAt (t : ℕ) :=
  GoodSend (Event.tapes k a.1) (Event.path k a.2) (Event.digits ∘ a.1) (Event.digits a.2) t

def requirement (t : ℕ) :=
  if t=j then ¬(inherited k j a t ∨ sentAt k a t) else inherited k j a t ∨ sentAt k a t

def fixedTest :=
  Guard (Event.terminal k ∘ a.1) (Event.terminal k a.2) ∧
  Contacts.Joined (Event.tapes k a.1) (45-j) (j+1) (Sibling (Event.path k a.2) j)

theorem preReq {t : ℕ} (h : t ≤ j) :
    (inherited k j a t ∨ sentAt k a t) ↔
    Direct (Event.tapes k a.1) (Event.path k a.2) (Event.digits ∘ a.1) (Event.digits a.2) t ∨
      Immediate (Event.tapes k a.1) (Event.path k a.2) t := by
  rw [inherited,if_pos h,sentAt,Direct]
  tauto

theorem postReq {t : ℕ} (h : j < t) :
    requirement k j a t ↔ Event.valid k a.1 a.2 t := by
  rw [requirement,if_neg h.ne',inherited,if_neg (not_le.mpr h)]
  constructor
  · rintro ((e|e)|e)
    · exact Or.inl (visitedJoined _ _ _ _ e)
    · exact Or.inl e
    exact Or.inr e
  exact fun e => e.imp_left Or.inr

theorem neededRanks (hj : j<44) :
    deepAt j k n a.1 a.2 ↔ fixedTest k j a ∧ ∀ t<44,requirement k j a t := by
  constructor
  · rintro ⟨⟨v,g⟩,_,nd,ni,old⟩
    refine ⟨⟨g,(v j hj).resolve_right (fun h => nd (Or.inr h))⟩,?_⟩
    intro t ht
    rcases lt_trichotomy t j with h|rfl|h
    · rw [requirement,if_neg h.ne,preReq k j a h.le]
      exact old _ h
    · rw [requirement,if_pos rfl,preReq k _ a le_rfl]
      exact fun h => h.elim nd ni
    exact (postReq k j a h).mpr (v _ ht)
  rintro ⟨⟨guard,support⟩,e⟩
  have z := e j hj
  rw [requirement,if_pos rfl,preReq k _ a le_rfl] at z
  have old (t : ℕ) (h : t < j) := e t (lt_trans h hj)
  simp_rw [requirement] at old
  refine ⟨⟨?_,guard⟩,hj,fun x => z (Or.inl x),fun x => z (Or.inr x),?_⟩
  · intro t ht
    rcases lt_trichotomy t j with h|rfl|h
    · exact prefixPass _ _ _ _ ht ((preReq k j a h.le).mp (by simpa only [if_neg h.ne] using old t h))
    · exact Or.inl support
    exact (postReq k j a h).mp (e _ ht)
  intro t h
  exact (preReq k j a h.le).mp (by simpa only [if_neg h.ne] using old t h)
end

variable {n : ℕ} (k : Fin 3) (j : ℕ) (a : Roster n) (w : Panels n)

theorem sameHelperPaths (A B : Bucket n) (h : ∀ i,(A i).1=(B i).1) :
    Event.tapes k A = Event.tapes k B := by
  have eq (x y : Ticket) (e : x.1=y.1) :
      Event.path k x=Event.path k y ∧ Event.turn x=Event.turn y := by
    obtain ⟨u,v⟩ := x
    obtain ⟨l,m⟩ := y
    change u=l at e
    subst u
    exact ⟨rfl,rfl⟩
  have ext (u v : Tapes (Fin n)) (f : u.pos=v.pos) (g : u.dir=v.dir) : u=v := by
    cases u;cases v;congr
  apply ext
  · exact funext (fun i => congrArg Path.site (eq (A i) (B i) (h i)).1)
  exact funext (fun i => (eq (A i) (B i) (h i)).2)

theorem identityReticket (x : Ticket) (u : Vector11) :
    (reticket x u).1=x.1 := by
  unfold reticket
  rfl

theorem sameCenter (x : Ticket) (u : Vector11) :
    Event.path k (reticket x u) = Event.path k x := by
  have e (p q : Ticket) (h : p.1=q.1) : Event.path k p=Event.path k q := by
    obtain ⟨l,v⟩ := p
    obtain ⟨m,w⟩ := q
    change l=m at h
    subst l
    rfl
  exact e (reticket x u) x (identityReticket x u)

theorem sameTerminal (x : Ticket) (u : Vector11) :
    Event.terminal k (reticket x u) = Event.terminal k x := by
  simp only [Event.terminal,Event.last,reread,sameCenter]

theorem fixedPanel :
    fixedTest k j (panelSet a w) ↔ fixedTest k j a := by
  have e := sameHelperPaths k (panelSet a w).1 a.1 (fun h => identityReticket (a.1 h) (fun i => (w i).1 h))
  have c : Event.path k (panelSet a w).2=Event.path k a.2 :=
    sameCenter k a.2 (fun i => (w i).2)
  have t : Event.terminal k (panelSet a w).2 = Event.terminal k a.2 :=
    sameTerminal k a.2 (fun i => (w i).2)
  have f : Event.terminal k ∘ (panelSet a w).1 = Event.terminal k ∘ a.1 :=
    funext (fun h => sameTerminal k (a.1 h) (fun i => (w i).1 h))
  rw [fixedTest,fixedTest,e,c,t,f]
end

variable {n : ℕ} (k : Fin 3) (j : ℕ) (a : Roster n) (w : Panels n)
def eligible (t : ℕ) (h : Fin n) :=
  step ((Event.tapes k a.1).pos h t) (!((Event.tapes k a.1).dir h t)) = Sibling (Event.path k a.2) t

def slotTime (i : Fin 11) (d : Fin 4) := 4*i.val+d.val
def localWin (i : Fin 11) (d : Fin 4) (p : Panel n i) :=
  ∃ h,eligible k a (slotTime i d) h ∧ digitAt _ p.2 (slotTime i d) ≤ digitAt _ (p.1 h) (slotTime i d)

def atSlot (i : Fin 11) (d : Fin 4) (p : Panel n i) :=
  let t := slotTime i d
  if t=j then ¬(inherited k j a t ∨ localWin k a i d p) else inherited k j a t ∨ localWin k a i d p

theorem panelBit (i : Fin 11) (d : Fin 4) :
    requirement k j (panelSet a w) (slotTime i d) ↔ atSlot k j a i d (w i) := by
  have e := sameHelperPaths k (panelSet a w).1 a.1 (fun h => identityReticket (a.1 h) (fun i => (w i).1 h))
  have h : slotTime i d/4=i.val := by unfold slotTime;omega
  unfold atSlot requirement inherited sentAt GoodSend localWin eligible
  rw [e]
  simp only [panelSet,sameCenter,Event.digits,reread,Function.comp_apply,
    ordinaryAt _ (slotTime i d) i h]

def blockPass (i : Fin 11) (p : Panel n i) := ∀ d,atSlot k j a i d p

theorem blockRule (hj : j<44) :
    deepAt j k n (panelSet a w).1 (panelSet a w).2 ↔
    fixedTest k j a ∧ ∀ i,blockPass k j a i (w i) := by
  rw [neededRanks _ _ _ hj,fixedPanel]
  apply and_congr_right
  intro _
  constructor
  · intro h i d
    exact (panelBit k j a w i d).mp (h _ (by unfold slotTime;omega))
  intro h t ht
  let i : Fin 11 := ⟨t/4,by omega⟩
  let d : Fin 4 := ⟨t%4,by omega⟩
  have q := (panelBit k j a w i d).mpr (h i d)
  rw [show slotTime i d=t by dsimp [i,d,slotTime];omega] at q
  exact q
end

variable {n : ℕ} (k : Fin 3) (j : ℕ) (a : Roster n)

def rankFactor (i : Fin 11) :=
  avg fun p => Masks.ind (blockPass k j a i p)

def panelFee :=
  Masks.ind (fixedTest k j a) * ∏ i,rankFactor k j a i

theorem allWords (hj : j<44) :
    (avg fun w => Masks.ind (deepAt j k n (panelSet a w).1 (panelSet a w).2)) =
      panelFee k j a := by
  have e (w : Panels n) :
      Masks.ind (deepAt j k n (panelSet a w).1 (panelSet a w).2) =
      Masks.ind (fixedTest k j a) * ∏ i,Masks.ind (blockPass k j a i (w i)) := by
    rw [blockRule k j a w hj,←Masks.allProduct (fun i => blockPass k j a i (w i))]
    unfold Masks.ind
    split_ifs <;> simp_all
  simp_rw [e]
  rw [avgTimes,panelProduct (fun i p => Masks.ind (blockPass k j a i p))]
  rfl

theorem conditionRanks (hj : j<44) (n : ℕ) :
    occurrenceCost (deepAt j) k n =
    Load.unitCap k * avg (fun a : Roster n => panelFee k j a) := by
  rw [occurrenceCost,avgTimes]
  apply congrArg (fun z => Load.unitCap k * z)
  have h := panelAverage (fun x : Roster n => Masks.ind (deepAt j k n x.1 x.2))
  rw [avgProd] at h
  simp_rw [allWords k j _ hj] at h
  exact h
end

section
section
section
section
set_option maxHeartbeats 350000
def owning : Probe → Fin 11
  | .early i _ | .later i _ => ⟨min (i/4) 10,by omega⟩
  | _ => 0

variable (k : Fin 3) (j : ℕ) (r a : Ticket) (u v : Vector11)
theorem readRank (i : ℕ) (e : u ⟨min (i/4) 10,by omega⟩ = v ⟨min (i/4) 10,by omega⟩) :
    Event.digits (reticket a u) i = Event.digits (reticket a v) i := by
  simp only [Event.digits,reread,Paths.ordinary]
  split
  · rename_i h
    have f : (⟨min (i/4) 10,by omega⟩:Fin 11) = ⟨i/4,h⟩ := by ext;dsimp;omega
    rw [f] at e
    rw [e]
  rfl

theorem sameRoute {a b : Ticket} (h : a.1=b.1) :
    Event.path k a = Event.path k b ∧ solo k a = solo k b := by
  obtain ⟨x,u⟩ := a
  obtain ⟨y,v⟩ := b
  change x=y at h
  subst y
  exact ⟨rfl,rfl⟩

theorem readDirect (i : ℕ) (e : u ⟨min (i/4) 10,by omega⟩ = v ⟨min (i/4) 10,by omega⟩) :
    directBit k r (reticket a u) i ↔ directBit k r (reticket a v) i := by
  have s : solo k (reticket a u) = solo k (reticket a v) := (sameRoute k (a:=reticket a u) (b:=reticket a v) rfl).2
  unfold directBit Direct GoodSend
  rw [s]
  simp only [readRank a u v i e]
  <;> rfl

theorem rankLocal (q : Probe) (e : u (owning q) = v (owning q)) :
    probe k j r (reticket a u) q ↔ probe k j r (reticket a v) q := by
  have s : solo k (reticket a u) = solo k (reticket a v) := (sameRoute k (a:=reticket a u) (b:=reticket a v) rfl).2
  have t : Event.path k (reticket a u) = Event.path k (reticket a v) := (sameRoute k (a:=reticket a u) (b:=reticket a v) rfl).1
  cases q with
  | early i b => rw [probe,probe,readDirect k r a u v i e,t]
  | later i ys => rw [probe,probe,readDirect k r a u v i e,s]
  | last i => simp only [probe,Event.terminal,Event.last,reread,t]
  | cover z => rw [probe,probe,s]
end

structure Separable (F : Ticket → ℚ) where
  row : Ticket → (i : Fin 11) → Fin (radix i.val) → ℚ
  split : ∀ a u,F (reticket a u) = ∏ i,row a i (u i)

namespace Separable
variable {F G : Ticket → ℚ} (L : Separable F) (M : Separable G)

def rate (a : Ticket) (i : Fin 11) := avg (L.row a i)
def price (a : Ticket) := ∏ i,L.rate a i

theorem product (a : Ticket) :
    avg (fun u => F (reticket a u)) = L.price a := by
  simp_rw [L.split]
  unfold price rate avg
  rw [prod_div_distrib,Fintype.prod_sum (L.row a)]
  simp only [Vector11,Fintype.card_pi,Nat.cast_prod]

theorem mean : avg F = avg L.price := by
  rw [rankRefresh F]
  exact congrArg avg (funext L.product)

def times : Separable (fun a => F a * G a) where
  row a i z := L.row a i z * M.row a i z
  split a u := by rw [L.split,M.split,prod_mul_distrib]

def constant (m : ℚ) : Separable (fun _ => m) where
  row _ i _ := if i=0 then m else 1
  split _ _ := by simp

def many {I : Type} (s : Finset I) (A : I → Ticket → ℚ) (h : ∀ x,Separable (A x)) :
    Separable (fun a => ∏ x ∈ s,A x a) where
  row a i z := ∏ x ∈ s,(h x).row a i z
  split a u := by
    rw [prod_comm (s:=univ) (t:=s)]
    exact prod_congr rfl (fun x _ => (h x).split a u)

variable (k : Fin 3) (j : ℕ) (r : Ticket)
def literal (q : Probe) (f : Prop → ℚ) : Separable (fun a => f (probe k j r a q)) where
  row a i z := if i=owning q then
    f (probe k j r (reticket a (Function.update (Paths.splitRanks a.2).1 i z)) q) else 1
  split a u := by
    rw [prod_eq_single (owning q)]
    · rw [if_pos rfl]
      exact congrArg f (propext (rankLocal k j r a u _ q (by simp)))
    · intro i _ e
      rw [if_neg e]
    simp

def base (b : Bool) : Separable (emptyFee k j r b) :=
  literal k j r (.early j b) (fun p => if p then 0 else 1)

def discount (q : Probe) (z : ℚ) : Separable (reduced k j r F q z) :=
  L.times (literal k j r q (fun p => if p then z else 1))

end Separable
end

namespace Separable
variable {F : Ticket → ℚ} (L : Separable F) (k : Fin 3) (j : ℕ) (r : Ticket)
    (q : Probe) (T : Finset Probe)
def forced (F : Ticket → ℚ) (n : ℕ) (x : Bucket n) :=
  fun a => F a * Masks.ind (probe k j r a q) *
    ∏ p ∈ T,Masks.ind (probe k j r a p ∨ collect k j r x p)

def witness (n : ℕ) (x : Bucket n) : Separable (forced k j r q T F n x) :=
  (L.times (literal k j r q Masks.ind)).times
    (many T (fun p a => Masks.ind (probe k j r a p ∨ collect k j r x p))
      (fun p => literal k j r p (fun e => Masks.ind (e ∨ collect k j r x p))))

theorem needRemainder {n : ℕ} (x : Bucket n) (a : Ticket) :
    (∏ p ∈ T,Masks.ind (probe k j r a p ∨ collect k j r x p)) =
    Masks.ind (funded k j r (T.filter fun p => ¬probe k j r a p) x) := by
  have e : funded k j r (T.filter fun p => ¬probe k j r a p) x ↔
      ∀ p ∈ T,probe k j r a p ∨ collect k j r x p := by
    constructor
    · exact fun h p hp => or_iff_not_imp_left.mpr (fun m => h p (mem_filter.mpr ⟨hp,m⟩))
    intro h p hp
    exact (h p (mem_filter.mp hp).1).resolve_left (mem_filter.mp hp).2
  rw [e]
  by_cases h : ∀ p ∈ T,probe k j r a p ∨ collect k j r x p
  · rw [Masks.ind,if_pos h]
    exact prod_eq_one fun p hp => if_pos (h p hp)
  rw [Masks.ind,if_neg h]
  push Not at h
  obtain ⟨p,hp,u,v⟩ := h
  exact prod_eq_zero hp (if_neg (not_or.mpr ⟨u,v⟩))

end Separable
end

namespace Separable
variable {F : Ticket → ℚ} (L : Separable F) (k : Fin 3) (j : ℕ) (r : Ticket)
    (q : Probe) (T : Finset Probe)

def charged (n : ℕ) (v : ℕ → ℚ) :=
  avg (fun x : Bucket n => ((∏ i,F (x i)) * v (countHits k j r q x)) *
    avg (L.witness k j r q T n x).price)

theorem swapped (n : ℕ) (v : ℕ → ℚ) :
    (avg fun a : Ticket => if probe k j r a q then
      F a * adjusted k j r F (T.filter fun p => ¬probe k j r a p) q n v else 0) =
    L.charged k j r q T n v := by
  unfold charged
  simp_rw [←Separable.mean,←avgTimes]
  rw [Paired.swapAvg]
  apply congrArg avg
  funext a
  simp only [adjusted]
  unfold forced
  by_cases h : probe k j r a q
  · rw [if_pos h,←avgTimes]
    apply congrArg avg
    funext x
    rw [needRemainder,Masks.ind,if_pos h,probeInvoice]
    ring
  simp [Masks.ind,h,avgConst]

theorem chargePivot (n : ℕ) (hq : q ∈ T) :
    weightedSweep k j r F (n+1) T =
      (n+1:ℚ)*L.charged k j r q T n reciprocalHits := by
  rw [pivotExact k j r F T q n hq,L.swapped]

end Separable
end

namespace Panel
abbrev Mask := Fin 4 → Prop

variable {A : Type} [Fintype A]
def finished (bad : Fin 4 → Prop) (x : Mask) := ∀ d,x d ↔ ¬bad d
def joinMask (x y : Mask) := fun d => x d ∨ y d

def iterate (bad : Fin 4 → Prop) :
    (n : ℕ) → (Fin n → A → Mask) → Mask → ℚ
  | 0,_,x => Masks.ind (finished bad x)
  | n+1,f,x => avg fun a =>
      iterate bad n (fun h => f h.succ) (joinMask x (f 0 a))

theorem foldMasks (bad : Fin 4 → Prop) (n : ℕ) (f : Fin n → A → Mask) (x : Mask) :
    iterate bad n f x =
    avg (fun y : Fin n → A => Masks.ind (finished bad (fun d => x d ∨ ∃ h,f h (y h) d))) := by
  induction n generalizing x with
  | zero =>
    have e (y : Fin 0 → A) : (fun d => x d ∨ ∃ h,f h (y h) d) = x := by
      funext d
      simp
    simp_rw [e,iterate,avgConst]
  | succ n ih =>
    rw [iterate,avgCongr (Fin.consEquiv (fun _ : Fin (n+1) => A)).symm,avgProd]
    apply congrArg avg
    funext a
    rw [ih]
    apply congrArg avg
    funext y
    simp only [Equiv.symm_symm,Fin.consEquiv_apply,Fin.exists_fin_succ,Fin.cons_zero,
      Fin.cons_succ,joinMask,or_assoc]

end Panel

variable {n : ℕ} (k : Fin 3) (j : ℕ) (a : Roster n) (i : Fin 11)
def winMask (target : Fin (radix i.val)) (h : Fin n) (z : Fin (radix i.val)) : Panel.Mask :=
  fun d => eligible k a (slotTime i d) h ∧ digitAt _ target (slotTime i d) ≤ digitAt _ z (slotTime i d)

def byMasks :=
  avg fun target => Panel.iterate (fun d => slotTime i d=j) n (winMask k a i target)
    (fun d => inherited k j a (slotTime i d))

theorem byMasksEq : rankFactor k j a i = byMasks k j a i := by
  unfold rankFactor byMasks
  rw [avgProd,Paired.swapAvg]
  apply congrArg avg
  funext target
  rw [Panel.foldMasks]
  apply congrArg avg
  funext y
  apply congrArg Masks.ind
  apply propext
  apply forall_congr'
  intro d
  simp only [Panel.finished,atSlot,localWin,winMask]
  by_cases e : slotTime i d=j <;> simp [e]
end

namespace Panel
variable {A : Type} [Fintype A] (bad x : Mask)
def signAt (S : Finset (Fin 4)) :=
  (∏ d ∈ S,if bad d then (1:ℚ) else -1) *
    ∏ d ∈ univ \ S,if bad d then (0:ℚ) else 1

def silentAt (S : Finset (Fin 4)) := ∏ d ∈ S,Masks.ind (¬x d)

theorem finishSplit :
    Masks.ind (finished bad x) =
    ∑ S ∈ univ.powerset,signAt bad S * silentAt x S := by
  have h (d : Fin 4) : Masks.ind (x d ↔ ¬bad d) =
      (if bad d then (1:ℚ) else -1)*Masks.ind (¬x d) +
      (if bad d then (0:ℚ) else 1) := by
    by_cases a : bad d <;> by_cases b : x d <;> norm_num [a,b,Masks.ind]
  rw [finished,Masks.allProduct]
  simp_rw [h]
  rw [Finset.prod_add]
  apply sum_congr rfl
  intro S _
  rw [prod_mul_distrib,signAt,silentAt,mul_right_comm]

theorem jointSilence {n : ℕ} (f : Fin n → Mask) (S : Finset (Fin 4)) :
    silentAt (fun d => x d ∨ ∃ h,f h d) S =
    silentAt x S * ∏ h,silentAt (f h) S := by
  have h (d) : Masks.ind (¬(x d ∨ ∃ i,f i d)) =
      Masks.ind (¬x d) * ∏ i,Masks.ind (¬f i d) := by
    rw [←Masks.allProduct]
    simp only [not_or,not_exists,Masks.ind]
    split_ifs <;> simp_all
  unfold silentAt
  simp_rw [h]
  rw [prod_mul_distrib,prod_comm (s:=S) (t:=univ)]

def signedMask (n : ℕ) (f : Fin n → A → Mask) :=
  ∑ S ∈ univ.powerset,(signAt bad S * silentAt x S) *
    ∏ h,avg (fun z => silentAt (f h z) S)

theorem maskSeries (n : ℕ) (f : Fin n → A → Mask) :
    iterate bad n f x = signedMask bad x n f := by
  rw [foldMasks]
  simp_rw [finishSplit,jointSilence,←mul_assoc]
  unfold avg
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro S _
  rw [←mul_sum,mul_div_assoc]
  apply congrArg (fun z => signAt bad S * silentAt x S * z)
  unfold avg
  rw [prod_div_distrib,Fintype.prod_sum (fun h z => silentAt (f h z) S)]
  simp only [Fintype.card_fun,Nat.cast_pow,prod_const,card_univ]

end Panel
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
