import SignLogCapReach2752

/-! See docs/reduction/SignLogCapFixed2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree Outside)
open Signer.Scan.Stores.OwnerOffer.Callback (Away)
open Signer.Scan.Attached.Route (OwnerInputs)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {h : Hash} {b : Bool} {y x : RowLabel} {d : Word} {l : Tree}
    {s t start u : MachineState} {ps qs : List Word} {xs ys : List RowLabel}

def fixedAddr (q : Word) : Prop :=
  q.toNat < 0x18f8 ∨ (0x1900 ≤ q.toNat ∧ q.toNat < 0x1928) ∨
    (0x70000 ≤ q.toNat ∧ q.toNat < 0x100000) ∨ 0x104000 ≤ q.toNat

def Fixed (s t : MachineState) : Prop :=
  ∀ q, fixedAddr q → t.getMem q = s.getMem q

theorem Fixed.inputs (a : Fixed s t) : OwnerInputs s t :=
  fun q bound => a q (by unfold fixedAddr; omega)

theorem Routed.fixed (go : Routed (.owner l) s u b y x ps d xs)
    (node : s.getReg .x4 = 0x101040) : Fixed s u := by
  obtain ⟨_,_,_,mem,_⟩ := go.rest
  have addr : alignToDword (Scan.cur s) = 0x101058 := by
    unfold Scan.cur
    rw [node]
    rfl
  intro q bound
  refine (congrFun mem q).trans (MachineState.getMem_setMem_ne ?_)
  intro e
  rw [e,addr] at bound
  exact absurd bound (by unfold fixedAddr; decide)

structure Remaining (start s : MachineState) (ps qs : List Word) : Prop where
  fixed : Fixed start s
  ptr : s.getReg .x20 = source s
  current : s.getReg .x20 = start.getReg .x20
  subset : ∀ q ∈ qs, q ∈ ps

theorem Reach.remaining (a : Reach (.owner l) (resumed h l) b y d start ps xs s qs ys)
    (ptr : start.getReg .x20 = source start) : Remaining start s ps qs := by
  induction a with
  | initial => exact ⟨fun _ _ => rfl,ptr,rfl,fun _ hq => hq⟩
  | @next w u v t ws x rest prev scan go resume get pc ih =>
    have back := owner_returns h l u v resume ((go.regs .x7 (by decide)).trans scan.row.lazy)
    have same := go.same back scan.row scan.zone
    refine ⟨?_,get.current.trans get.same.address.symm,
      get.current.trans (same.address.trans (ih.ptr.symm.trans ih.current)),?_⟩
    · intro q bound
      refine (congrFun get.mem q).trans ((resume.1.frame q ?_ ?_).trans
        ((go.fixed scan.zone.root q bound).trans (ih.fixed q bound)))
      · unfold Away Outside
        unfold fixedAddr at bound
        refine ⟨by omega,by omega,by omega,?_⟩
        rintro rfl
        exact absurd bound (by decide)
      · rintro rfl
        exact absurd bound (by unfold fixedAddr; decide)
    · intro q hq
      apply ih.subset
      cases ws with
      | nil => exact hq
      | cons p _ => exact List.mem_cons_of_mem p hq

end Alias29.U2752.LogHeads.Bucket.Site
