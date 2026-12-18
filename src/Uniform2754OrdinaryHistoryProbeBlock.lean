import Uniform2754OrdinaryHistoryProbeFixed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

set_option maxHeartbeats 300000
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
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
