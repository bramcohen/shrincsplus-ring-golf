import SignLogCapWalkDescent2752
import SignLogCapWalkPhysical2752
import SignLogCapChildLive2752

/-! Preserve exactly the occupied link words. An old twin's flag and
the indexed next pointer need not stay fixed. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan
open Stores.OwnerOffer (Entry)
open LogHeads.Bucket.Site.ChildInsert (LiveTip CacheOK Retained)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

def ChildrenAt (P : Nat → Word → Prop) (s : MachineState) (x : Word) : Nat → Prop
  | 0 => LiveTip s x
  | j+1 => P j (Lower.children s x).1 ∧ P j (Lower.children s x).2

structure Slots (P : Nat → Word → Prop) (s : MachineState) : Prop where
  valid : ∀ j x, P j x → Entry x
  links : ∀ j x, P j x → ChildrenAt P s x j

variable {s t entry : MachineState} {P Q : Nat → Word → Prop} {q : Hash}
    {d : Nat} {z : Word}

theorem Slots.moveOne (a : Slots P s) (keep : Retained s t)
    (extend : ∀ j x, P j x → Q j x)
    (pair : ∀ j x, P j x → t.getMem (x+16) = s.getMem (x+16))
    (height : t.getMem 4376 = s.getMem 4376)
    (j : Nat) (x : Word) (old : P j x) : ChildrenAt Q t x j := by
  have h := a.links j x old
  cases j with
  | zero => exact LiveTip.move h keep height (pair _ _ old)
  | succ j =>
    rw [ChildrenAt,Lower.children,pair _ _ old]
    rw [ChildrenAt,Lower.children] at h
    exact ⟨extend _ _ h.1,extend _ _ h.2⟩

theorem Slots.move (a : Slots P s) (keep : Retained s t)
    (pair : ∀ j x, P j x → t.getMem (x+16) = s.getMem (x+16))
    (height : t.getMem 4376 = s.getMem 4376) : Slots P t :=
  ⟨a.valid,a.moveOne keep (fun _ _ h => h) pair height⟩

theorem Slots.append (a : Slots P s) (keep : Retained s t)
    (pair : ∀ j x, P j x → t.getMem (x+16) = s.getMem (x+16))
    (extend : ∀ j x, P j x → Q j x)
    (cover : ∀ j x, Q j x → P j x ∨ j = d ∧ x = z)
    (height : t.getMem 4376 = s.getMem 4376)
    (valid : Entry z) (new : ChildrenAt Q t z d) : Slots Q t := by
  constructor
  · intro j x h
    rcases cover _ _ h with old | ⟨rfl,rfl⟩
    · exact a.valid _ _ old
    · exact valid
  · intro j x h
    rcases cover _ _ h with old | ⟨rfl,rfl⟩
    · exact a.moveOne keep extend pair height j x old
    · exact new

theorem Slots.menu (a : Slots P s) (cache : CacheOK q entry s)
    (height : s.getMem 4376 = entry.getMem 4376) (x : Word)
    (hx : P 0 x) : PathWire.MenuLinks (s.setReg .x17 x) := by
  have live : LiveTip s x := a.links 0 x hx
  obtain ⟨g,old,rfl,v,b,act,links,flags⟩ := live
  have ok : CacheOK q entry (s.setReg .x17 g.dest) := cache
  exact ok.physicalLinks v b (by rw [← height]; exact act) (by simp [MachineState.setReg,MachineState.getReg])
    (links 0 (by decide)) (links 1 (by decide)) flags

theorem Slots.stored {k : Fin 4} (a : Slots P s)
    (left : P (OwnerPath.top (PathWire.owner k)) (s.getReg .x17))
    (right : P (OwnerPath.top (PathWire.owner k)) (s.getReg .x18)) : Stored s k P :=
  ⟨left,right,a.valid,fun j x h => a.links (j+1) x h⟩

#print axioms Slots.move
#print axioms Slots.append
#print axioms Slots.menu
#print axioms Slots.stored
end Alias29.U2752.LogCap.OwnerWalk
