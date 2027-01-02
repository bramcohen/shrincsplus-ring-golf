import Uniform2754OrdinaryHistoryProbeGeometry
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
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
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
