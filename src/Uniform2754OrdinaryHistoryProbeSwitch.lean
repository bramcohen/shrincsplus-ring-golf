import Uniform2754OrdinaryHistoryProbeGeometry
import Uniform2754OrdinaryHistoryProbeGatePrice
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


#print axioms fixedPanel
end

section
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

#print axioms blockRule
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

#print axioms allWords
#print axioms conditionRanks
end

section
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

#print axioms byMasksEq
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

#print axioms maskSeries
end Panel
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
