import SignLogOwnerSetup2752
import SignOwnerHeapTurn
import SignOwnerSeekBudget

/-! The resized first-pass owner rows of the failure-log image give
the same active-heap and waiting-frame invariants at seek entry. -/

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

def capacities (h : Height) : List Nat :=
  [0,12250,2640,1250] ++ (capacity h).drop 4

theorem sizes (h : Height) : Schedule (rows h) (capacities h) 1 := by
  cases h <;> repeat' first | refine And.intro rfl ⟨rfl,rfl,?_⟩ | exact True.intro

theorem fits (h : Height) : FitsRows (capacities h) 1 0x104000 h.count := by
  cases h <;> simp only [capacities,capacity,List.drop_succ_cons,List.drop_zero,
    List.cons_append,List.nil_append,FitsRows] <;> decide

theorem fields (h : Height) : SetupFields (rows h) (moduli h) := by
  cases h <;> repeat' first | refine And.intro (And.intro rfl ?_) ?_ | exact True.intro
  all_goals intro e; first | rfl | contradiction

theorem divisors (h : Height) : Checks (rows h) (moduli h) 1 h.count := by
  cases h <;> repeat' refine And.intro (fun lt => ?_) ?_
  all_goals first
    | exact ⟨rfl,by unfold Uniform2752.JoinLabel.Fits; decide,rfl⟩
    | exact False.elim (by revert lt; decide)
    | rw [Checks]; decide

variable {s t : MachineState} {h : Height} {j : Nat}

private def past : List Nat → Nat → Word → Word
  | [],_,a => a
  | d::ds,i,a => past ds (2*i) (rowEnd a d i)

private theorem final_ptr {rs : List Row} {cs : List Nat} {i : Nat}
    (trace : RowsTrace rs i s t) (valid : Schedule rs cs i)
    (heap : s.getReg .x13 = 0x101000) :
    t.getReg .x9 = past cs i (s.getReg .x9) := by
  induction trace generalizing cs with
  | nil =>
    cases cs with
    | nil => rfl
    | cons => exact False.elim valid
  | @cons i s v w t r rs prep walk _ ih =>
    cases cs with
    | nil => exact False.elim valid
    | cons c cs =>
      rw [Schedule] at valid
      obtain ⟨setup,guard,_,more⟩ := valid
      obtain ⟨_,_,ptr,base,_,d,e⟩ := prep.layout setup
      obtain ⟨move,pos,_⟩ := walk.installed guard (base.trans heap) d e
      rw [ih more (move.base.trans (base.trans heap)),pos,ptr,past]

def arenaEnd : Height → Word
  | .four => 0x4c9520
  | .five => 0x4e3c20
  | .six => 0x562520

theorem Built.arena (b : Built h s t) :
    t.getReg .x9 = arenaEnd h ∧ (t.getReg .x9).toNat < 0x800000 := by
  obtain ⟨_,_,trace,base,heap,_,_,_,ptr,_⟩ := b.rowsDone
  rw [ptr,final_ptr trace (sizes h) heap,base]
  cases h <;> decide

theorem Built.nodes (b : Built h s t) : Nodes (capacities h) 1 0x104000 t := by
  obtain ⟨_,_,trace,base,heap,id,_,_,_,mem⟩ := b.rowsDone
  have n := trace.nodes (sizes h) (by decide) heap (fun _ => id)
  rw [base] at n
  exact n.keep mem

theorem Built.initial (b : Built h s t) (lo : 1 ≤ j) (hi : j < 2*h.count) :
    Bounds h t j 0 ∧ t.getMem (framePtr j+24) = 0 :=
  Signer.Scan.Stores.Owner.Heap.read b.nodes (fits h) lo hi

theorem Built.inventory (b : Built h s t) : Inventory h t (fun _ => 0) := by
  obtain ⟨_,_,trace,_,heap,id,_,_,_,mem⟩ := b.rowsDone
  exact ⟨fun _ lo hi => (b.initial lo hi).1,fun _ lo hi =>
    modulus_of_rows trace (sizes h) (fields h) (divisors h) heap id mem lo hi⟩

theorem Built.active (b : Built h s t) (stack : s.getReg .x2 = 0x18d0) :
    Active h t (fun _ => 0) ∧
      ∀ j, 1 ≤ j → j < h.count → Waiting t (fun _ => 0) j 0 := by
  obtain ⟨_,_,trace,_,heap,id,entry,exit,_,_⟩ := b.rowsDone
  have p := exit.trans ((trace.installed (sizes h) (by decide) heap (fun _ => id)).2.1.trans entry)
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
  have shape : Seek.Shape h.count (capacities h) 1 := by
    cases h <;> simp only [capacities,capacity,List.drop_succ_cons,List.drop_zero,
      List.cons_append,List.nil_append,Seek.Shape] <;> decide
  have amount : Seek.scheduled (capacities h) 1 = allowance h := by cases h <;> decide
  rw [Seek.funds_of_nodes b.inventory b.nodes shape le_rfl,amount]
  exact Nat.zero_add _

theorem Built.params (b : Built h s t) (a : Menu.Parameters s) : Menu.Parameters t := by
  refine a.keep (fun x high => b.keep x ?_) (b.keep _ (by unfold OutsideTree; decide))
  refine ⟨?_,by omega⟩
  rintro rfl
  exact absurd high (by decide)

#print axioms Built.inventory
#print axioms Built.active
#print axioms Built.params
#print axioms Built.arena
#print axioms Built.funds
end Alias29.U2752.SignerLog.OwnerSetup
