import Alias29ContactsMarkDistinct
import Uniform2754HighSourceOrbitGhost
import Uniform2754HighSourceOrbitHistory
import Uniform2754HighSourceOrbitIndependentScore
import Uniform2754HighSourceOrbitRouting
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 17000

variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44) (y : Ticket)

structure Part (n : ℕ) where
  u : Joint.Query
  age : u.floorAge = floor k i
  p : ℕ → ℚ
  nn : ∀ a,0 ≤ p a
  C : Programs (firstFrame k y i) k (i+1) u
  init : ∀ a d s e,(C a d s e).P=tight s (firstFrame k y i) k (i+1)
  D : Bucket 3 → Bool → Demands u C n
  budget : ∀ x v,prefixBill k i y u p C (D x v) x
  grid : Joint.Grid
  nextStep : ∀ a d, a+d≤u.total → ∀ s e,e ∈ Joint.terms.toFinset → (s=.full ∨ u.floorAge=0) →
      futureSum (C a d s e) ≤ shifted grid u.grant a d e


def subtotal (R : Part k i y n) (x : Bucket 3) (s : Shape) (b : Bucket n) :=
  invoices R.u R.C (R.D x false) x s b + invoices R.u R.C (R.D x true) x s b

def row (R : Part k i y n) (x : Bucket 3) :=
  collect R.u.floorAge (fun s => avg (subtotal k i y R x s))

include hn in
theorem orbitRowPay (early : i<8) (R : Part k i y n) :
    avg (row k i y R) ≤ incoming R.u (perTriple n R.p) (adjusted R.u R.C) := by
  rw [←balance]
  apply avgMono
  intro x
  let rawD := combine k i y R.u R.C (R.D x false) (R.D x true)
  let D := restricted R.u R.C x rawD
  let q := perTriple n R.p
  let L := adjusted R.u R.C
  have budget : charged R.u q L D := normalizeFees R.u R.p R.C hn R.nn x rawD
    (pairBudget k i y R.u R.p R.C _ _ early R.init x (R.budget x false) (R.budget x true))
  have cover (s b) : subtotal k i y R x s b ≤ invoices R.u L D x s b := by
    unfold L D rawD subtotal
    apply le_of_eq
    rw [invoicesEq,invoiceAdd]
  unfold row
  by_cases h : R.u.floorAge=0
  · rw [h]
    exact receipt R.u q L D budget x h (fun s => subtotal k i y R x s) cover
  have eq : disburse R.u q L x = reserve R.u q L x .full := by
    unfold disburse fee collect reserve
    simp only [if_neg h,add_zero]
  change _ ≤ disburse R.u q L x
  rw [eq]
  simp only [collect,if_neg h,add_zero]
  exact (avgMono (cover .full)).trans (invoiceBound R.u q L D budget x .full)
include hn in
theorem rowScore (early : i<8) (R : Part k i y n) :
    (n.descFactorial 3:ℚ)*avg (row k i y R) ≤ score R.u R.p R.grid := by
  have z := controlFees R.u R.C R.grid R.nextStep
  have w := (orbitRowPay k i hn y early R).trans
    (calculation _ _ _ _ (fun a => div_nonneg (R.nn a) (by positivity)) z)
  exact (mul_le_mul_of_nonneg_left w (by positivity : (0:ℚ)≤n.descFactorial 3)).trans_eq
    (scoreDiv R.u R.p hn R.grid)

variable {J : Type} [Fintype J] (cut : Shape → ℕ) (R : J → Part k i y n)
def totalCover :=
  ∀ x s b v,transfer k i hn hi y s (cut s) x b v ≤
    ∑ j,invoices (R j).u (R j).C ((R j).D x v) x s b

theorem gather (h : totalCover k i hn hi y cut R) (x : Bucket 3) :
    collect (floor k i) (fun s => avg (pairCost k i hn hi y s (cut s) x)) ≤
      ∑ j,row k i y (R j) x := by
  have bound (s) : avg (pairCost k i hn hi y s (cut s) x) ≤
      ∑ j,avg (subtotal k i y (R j) x s) := by
    rw [←avgSeries]
    apply avgMono
    intro b
    unfold subtotal pairCost
    rw [sum_add_distrib]
    exact add_le_add (h x s b false) (h x s b true)
  unfold row collect
  simp_rw [Part.age]
  by_cases a : floor k i=0
  · simp only [a,if_true,sum_add_distrib]
    exact add_le_add (bound .full) (add_le_add (bound .left) (bound .right))
  simp only [if_neg a,add_zero]
  exact bound .full

theorem groupScore (early : i<8) (h : totalCover k i hn hi y cut R) :
    (n.descFactorial 3:ℚ)*avg (folded k i hn hi y) ≤
      ∑ j,score (R j).u (R j).p (R j).grid := by
  have w := avgMono (gather k i hn hi y cut R h)
  rw [avgSeries] at w
  have m : avg (folded k i hn hi y) ≤
      avg (fun x => collect (floor k i) (fun s => avg (pairCost k i hn hi y s (cut s) x))) := by
    unfold collect
    by_cases a : floor k i=0
    · simp only [a,if_true]
      rw [avgPlus,avgPlus,pairAvg,pairAvg,pairAvg]
      unfold folded collect marginal
      simp only [if_true]
      exact le_of_eq (by rw [avgPlus,avgPlus])
    simp only [if_neg a,add_zero]
    rw [pairAvg]
    exact avgMono fun x => fullOnly k i hn hi y x a
  refine (mul_le_mul_of_nonneg_left (m.trans w) (by positivity : (0:ℚ)≤n.descFactorial 3)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ => rowScore k i hn y early (R j)
#print axioms groupScore
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch Deck
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

theorem original (t : Fin 46) (c : ℕ) (x z : Ticket) (v : Bool) :
    known t c (actualTicket t c x z v) x := by
  cases v with
  | true => exact knownTrans t c (invertKnown t c _) (preservedTail t c x z)
  | false => exact ⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩

variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44) (y : Ticket)
    (s : Shape) (cut : ℕ) (x : Bucket 3) (b : Bucket n) (v : Bool) (z : Ticket)

theorem detachedWitnessed (h : 0 < detached k i hn hi y s cut x b v z) :
    (∀ j,prep (base s k y i) (realSeat j) (x j)) ∧
    bridge (clock s i hi) cut ((firstFrame k y i).turnBit false)
      (actualTicket (clock s i hi) cut (x 2) z v)
      (virtualTicket (clock s i hi) cut (x 2) z v) (x 2) := by
  unfold detached at h
  dsimp only at h
  split at h
  next dir =>
    let t := clock s i hi
    let a := actualTicket t cut (x 2) z v
    have rawHere : raw s k y i hn b (Function.update x 2 a) := by
      by_contra no
      simp [Masks.ind,show ¬raw s k y i hn b (Function.update x 2
        (actualTicket (clock s i hi) cut (x 2) z v)) from no] at h
    have m := threeHere s k y i hn b _ rawHere
    have eq := knownSite k (original t cut (x 2) z v) t.val le_rfl
    change (Event.path k a).site (i+1+s.b)=(Event.path k (x 2)).site (i+1+s.b) at eq
    simp only [markerTriple,marker,Function.update_self,
      Function.update_of_ne (by decide : (0:Fin 3)≠2),
      Function.update_of_ne (by decide : (1:Fin 3)≠2),eq] at m
    refine ⟨?_,branchBridge t cut _ (x 2) z v dir⟩
    intro j
    fin_cases j
    · exact m.1
    · exact m.2.1
    exact ⟨m.2.2,dir⟩
  exact False.elim ((lt_irrefl 0) h)

theorem detachedHistory (h : 0 < detached k i hn hi y s cut x b v z) (small : i≤42) (lag : ℕ) (l : lag ≤3) :
    ∃ o : Owners (base s k y i) lag, contacts o x ∧ eachVisit s k y i x lag o := by
  let V := fun j => allContacts s k y i (x j)
  have init := (detachedWitnessed k i hn hi y s cut x b v z h).1
  obtain ⟨o,p,t,q⟩ := assignVisits (by omega : i+1≤43) l V x init
    (fun j => realContacts s k y i (x j))
  refine ⟨o,⟨?_,p.2⟩,?_⟩
  · intro j d r e
    have w := p.1 j
    rw [e] at w
    exact w.2
  intro j d hi hit outside
  obtain ⟨v,m,rfl⟩ := included s k y i (x j) (realSeat j) (init j)
    d hi hit outside
  refine ⟨t j v m,?_⟩
  intro z hz
  obtain ⟨a,e,p⟩ := (q z).mp hz j v m
  refine ⟨a,e,?_⟩
  intro r hr
  rw [show r=⟨i+1+v.age,by omega⟩ from Fin.ext hr]
  exact p.trans (realContacts s k y i (x j) v m).symm
#print axioms detachedHistory
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch Deck Paths
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44) (y : Ticket)
    (s : Shape) (x : Bucket 3) (b : Bucket n) (v : Bool) (z : Ticket)

def fixedSite := Classical.epsilon (fun u : Site =>
    (firstFrame k y i).atSite s.b u (1024+size s.b))

def fixedCut := pivot k y (clock s i hi) ((firstFrame k y i).turnBit false) (fixedSite k i y s)

theorem fixedHit {a : Ticket} (h : right s (firstFrame k y i) k (i+1) a) :
    (Event.path k a).site (clock s i hi).val=fixedSite k i y s ∧
    (firstFrame k y i).atSite s.b (fixedSite k i y s) (1024+size s.b) := by
  have hit : (firstFrame k y i).atSite s.b (fixedSite k i y s) (1024+size s.b) :=
    Classical.epsilon_spec (show ∃ u,(firstFrame k y i).atSite s.b u (1024+size s.b) from ⟨(Event.path k a).site (i+1+s.b),h⟩)
  exact ⟨FrameOf.siteUnique h hit,hit⟩

def route (t : Fin 46) (u : Site) (a w r : Ticket) :=
  let out := (firstFrame k y i).turnBit false
  (∀ d,t.val+1+d≤46 → (Event.path k a).site (t.val+1+d) =
    walk (nextSite k y i s.b u t w) (resume t out w r) (t.val+1) d) ∧
  (∀ d,t.val<d → Sibling (Event.path k a) d=Sibling (Event.path k y) d →
    Event.digits (resume t out w r) d=Event.digits a d) ∧
  transferredEnd k y i s.b u t w r=Event.terminal k a

theorem physicalRoute (early : i<8)
    (h : 0 < detached k i hn hi y s (fixedCut k i hi y s) x b v z) :
    let t := clock s i hi
    let c := fixedCut k i hi y s
    route k i y s t (fixedSite k i y s)
      (actualTicket t c (x 2) z v) (virtualTicket t c (x 2) z v) (x 2) := by
  let t := clock s i hi
  let c := fixedCut k i hi y s
  obtain ⟨h0,e⟩ := detachedWitnessed k i hn hi y s c x b v z h
  have init : right s (firstFrame k y i) k (i+1) (x 2) := (h0 2).1
  obtain ⟨first,hit⟩ := fixedHit k i hi y s init
  have atSite := (knownSite k (original t c (x 2) z v) t.val le_rfl).trans first
  have small : s.b≤1 := by cases s <;> decide
  have short : t.val<44 := by change i+1+s.b<44;omega
  exact ⟨ownerPath atSite hit e,fun _ lt sent => laterRank rfl (by omega) atSite hit e lt sent,
    guardEnd short atSite hit e⟩
#print axioms physicalRoute
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 16000

variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44) (y : Ticket)
    (s : Shape) (x : Bucket 3) (b : Bucket n) (v : Bool) (z : Ticket)

theorem detachedCover {lag : ℕ} (o : Owners (base s k y i) lag)
    (c : Choices s (firstFrame k y i) k (i+1) lag (layout o.labels))
    (D : Claim c n) (r : ℚ)
    (h : 0 < detached k i hn hi y s (fixedCut k i hi y s) x b v z)
    (a : contacts o x) (p : supplied o c D b r) :
    coveredBy c D x b r := by
  have live : o.holds x := by
    refine ⟨?_,a.2⟩
    intro j
    have q := (detachedWitnessed k i hn hi y s _ x b v z h).1 j
    cases l : (o.plans j).stop with
    | none => exact q
    | some w =>
      obtain ⟨d,u⟩ := w
      exact ⟨q,a.1 j d u l⟩
  obtain ⟨_,g,hg⟩ := arrange o.labels
  right
  refine ⟨g,?_⟩
  intro t m
  obtain ⟨j,pay,p0,u,w⟩ := p t (sortedOrbit hg m)
  refine ⟨j,pay,?_⟩
  rw [p0,u]
  have q := o.book t x live
  exact ⟨q.1,w _ q.2⟩

variable (u : Joint.Query) (C : Programs (firstFrame k y i) k (i+1) u)
    (D : Ticket → Demands u C n)

def blend : Demands u C n := fun a d s e g j b => avg fun w => D w a d s e g j b

theorem blendEq :
    avg (fun w => invoices u C (D w) x s b) = invoices u C (blend k i y u C D) x s b := by
  unfold invoices
  rw [avgFinite]
  refine sum_congr rfl fun a _ => ?_
  rw [avgFinite]
  refine sum_congr rfl fun d _ => ?_
  rw [avgFinite]
  refine sum_congr rfl fun e _ => ?_
  unfold request blend
  simp_rw [div_eq_mul_inv]
  have both {X : Type} [Fintype X] (f : X → ℚ) (r : ℚ) :
      avg (fun w => f w*r)=avg f*r := by
    unfold avg
    rw [←sum_mul,div_mul_eq_mul_div]
  rw [both,avgSeries]
  apply congrArg (· * _)
  refine sum_congr rfl fun g _ => ?_
  rw [avgSeries]
  exact sum_congr rfl fun j _ => both _ _
#print axioms blendEq
#print axioms detachedCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 17500

variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44) (y : Ticket)
    {J : Type} [Fintype J] (R : J → Part k i y n)

def streams (P : Part k i y n) := Bucket 3 → Bool → Ticket → Demands P.u P.C n

def partialSum (P : Part k i y n) (F : Parts) :=
  ∑ a ∈ range (P.u.total+1),∑ d ∈ range (P.u.total-a+1),∑ e ∈ Joint.terms.toFinset,F a d e

structure Producer where
  fees : ∀ j,streams k i y (R j)
  nn : ∀ j x v z a d s e g l b,0 ≤ fees j x v z a d s e g l b
  weight : ∀ j x v, (R j).D x v=blend k i y (R j).u (R j).C (fees j x v)
  supply : ∀ x s b v z,0 < detached k i hn hi y s (fixedCut k i hi y s) x b v z →
    ∃ F : J → Parts,
      detached k i hn hi y s (fixedCut k i hi y s) x b v z ≤
        ∑ j,partialSum k i y (R j) (F j) ∧
      ∀ j,availableRoutes s k y i (R j).u (R j).C (fees j x v z) x b (F j)

theorem producerCover (P : Producer k i hn hi y R) :
    totalCover k i hn hi y (fixedCut k i hi y) R := by
  intro x s b v
  unfold transfer
  simp_rw [P.weight,←blendEq]
  rw [←avgSeries]
  apply avgMono
  intro z
  by_cases h : 0 < detached k i hn hi y s (fixedCut k i hi y s) x b v z
  · obtain ⟨F,m,q⟩ := P.supply x s b v z h
    apply m.trans
    apply sum_le_sum
    intro j _
    unfold partialSum invoices
    apply sum_le_sum
    intro a ha
    apply sum_le_sum
    intro d hd
    apply sum_le_sum
    intro e he
    rw [mem_range] at ha hd
    have w := List.mem_toFinset.mp he
    apply requestBound _ w _ _ _ (fun g l => P.nn j x v z a d s e g l b)
    by_cases p : 0 < F j a d e
    · obtain ⟨o,rfl,c,u⟩ := q j a d (by omega) e w p
      exact detachedCover k i hn hi y s x b v z o _ _ _ h c u
    exact Or.inl (le_of_not_gt p)
  exact (le_of_not_gt h).trans (sum_nonneg fun j _ => sum_nonneg fun a _ =>
    sum_nonneg fun d _ => sum_nonneg fun e _ =>
      requestNN _ _ x b (fun g l => P.nn j x v z a d s e g l b))
#print axioms producerCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return

