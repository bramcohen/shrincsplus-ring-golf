import SignLogOwnerSetup2752
import SignOwnerHeapTurn
import SignOwnerSeekBudget

/-! Compute the arena end before the head clear, then read the complete
first-pass inventory and allowance at seek entry in the capped signer. -/

namespace Alias29.U2752.SignerLog.OwnerSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores
open Signer.Scan.Stores.Owner
open Signer.Scan.Stores.Owner.Heap
open TopSeek (word)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2800000

open LogRows (caps)

variable {s t : MachineState} {h : Height} {j : Nat}

/-- The head banks lie above all the frame descriptors. Only the frame
prefix needs to agree to recover the nodes after the clear. -/
private theorem preserve_nodes {cs : List Nat} {i : Nat} {a : Word}
    (n : Nodes cs i a s) (fit : FitsRows cs i a h.count) (prior : Prior 128 s t) :
    Nodes cs i a t := by
  induction cs generalizing i a with
  | nil => exact True.intro
  | cons c cs ih =>
    rw [Nodes] at n ⊢
    rw [FitsRows] at fit
    obtain ⟨_,_,_,kind,tail⟩ := fit
    refine ⟨fun j hj => prior.node ?_ (n.1 j hj),ih n.2 tail⟩
    have bound := (width h).2
    split at kind <;> omega

theorem Built.nodes (b : Built h s t) : Nodes (caps h) 1 0x104000 t := by
  obtain ⟨_,_,trace,base,heap,id,_,_,prior,_⟩ := b.rowsDone
  have nodes := trace.nodes (LogRows.layout h) (by decide) heap (fun _ => id)
  rw [base] at nodes
  exact preserve_nodes nodes (LogRows.fits h) prior

theorem Built.initial (b : Built h s t) (lo : 1 ≤ j) (hi : j < 2*h.count) :
    Bounds h t j 0 ∧ t.getMem (framePtr j+24) = 0 :=
  Signer.Scan.Stores.Owner.Heap.read b.nodes (LogRows.fits h) lo hi

theorem Built.active (b : Built h s t) (stack : s.getReg .x2 = 0x18d0) :
    Active h t (fun _ => 0) ∧
      ∀ j, 1 ≤ j → j < h.count → Waiting t (fun _ => 0) j 0 := by
  obtain ⟨_,_,trace,_,heap,id,entry,exit,_,_⟩ := b.rowsDone
  have p := exit.trans
    ((trace.installed (LogRows.layout h) (by decide) heap (fun _ => id)).2.1.trans entry)
  simp only [Owner.ports,Prod.mk.injEq] at p
  refine ⟨⟨b.inventory,b.base.trans stack,b.seek.root,b.seek.pass,
    ⟨p.1,p.2.1,p.2.2.1,p.2.2.2,b.seek.radix⟩⟩,?_⟩
  intro j lo hi
  have zero := (b.initial lo (by omega)).2
  refine ⟨?_,?_,rfl,rfl⟩
  · rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,zero]
    rfl
  · rw [word,show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,zero]
    rfl

def allowance : Height → Nat
  | .four => 528004
  | .five => 477284
  | .six => 711812

theorem Built.funds (b : Built h s t) : Seek.remaining h t = allowance h := by
  have shape : Seek.Shape h.count (caps h) 1 := by
    cases h <;> simp only [caps,capacity,List.drop_succ_cons,List.drop_zero,
      List.cons_append,List.nil_append,Seek.Shape] <;> decide
  have amount : Seek.scheduled (caps h) 1 = allowance h := by cases h <;> decide
  rw [Seek.funds_of_nodes b.inventory b.nodes shape le_rfl,amount]
  exact Nat.zero_add _

theorem Built.params (b : Built h s t) (a : Menu.Parameters s) : Menu.Parameters t := by
  refine a.keep (fun x high => b.frame x ?_ (.inr (by omega)))
    (b.frame _ (by unfold OutsideTree; decide) (.inl (by decide)))
  refine ⟨?_,by omega⟩
  rintro rfl
  exact absurd high (by decide)

#print axioms Built.nodes
#print axioms Built.initial
#print axioms Built.inventory
#print axioms Built.active
#print axioms Built.params
#print axioms Built.funds
end Alias29.U2752.SignerLog.OwnerSetup
