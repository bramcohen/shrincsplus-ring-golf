import SignLogCapChildControl2752

/-! The registers and packet position at an owner seek.
See SignLogCapChildInsert2752.md, "Interface at the next seek". -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree Snapshot Outside)
open Signer.Scan.Stores.OwnerOffer.Callback (Away)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

structure ChildReady (s : MachineState) : Prop where
  stack : s.getReg .x2 = 0x18d0
  radix : s.getReg .x27 = 131
  hash : s.getReg .x5 = 0
  src : s.getReg .x10 = 0x2000
  len : s.getReg .x11 = 64
  dst : s.getReg .x12 = 0x2040
  packet : s.getMem 0x2008 = s.getMem 4320
  ctrl : s.getMem 0x100008 = s.getMem 4320

variable {s t u start : MachineState} {l : Tree} {h : Hash} {d : Word}
  {b : Bool} {x y : RowLabel} {ps qs : List Word} {xs ys : List RowLabel}

private theorem ChildReady.move (a : ChildReady s)
    (reg : ∀ r, r ∈ [.x2,.x27,.x5,.x10,.x11,.x12] → t.getReg r = s.getReg r)
    (mem : ∀ q : Word, q.toNat ≤ 0x100008 → t.getMem q = s.getMem q) :
    ChildReady t :=
  ⟨(reg _ (by decide)).trans a.stack,(reg _ (by decide)).trans a.radix,
   (reg _ (by decide)).trans a.hash,(reg _ (by decide)).trans a.src,
   (reg _ (by decide)).trans a.len,(reg _ (by decide)).trans a.dst,
   (mem _ (by decide)).trans (a.packet.trans (mem _ (by decide)).symm),
   (mem _ (by decide)).trans (a.ctrl.trans (mem _ (by decide)).symm)⟩

theorem ChildReady.reload (a : ChildReady s) (get : Reload s t) : ChildReady t := by
  apply a.move _ (fun q _ => congrFun get.mem q)
  intro r hr
  cases r <;> first | exact absurd hr (by decide) | exact get.regs _ (by decide)

theorem ChildReady.route (a : ChildReady s) (node : s.getReg .x4 = 0x101040)
    (go : Routed (.owner l) s u b y x ps d xs) : ChildReady u := by
  apply a.move
  · intro r hr
    cases r <;> first | exact absurd hr (by decide) | exact go.regs _ (by decide)
  intro q lo
  obtain ⟨_,_,_,mem,_⟩ := go.rest
  refine (congrFun mem q).trans (MachineState.getMem_setMem_ne ?_)
  intro eq
  rw [eq,Scan.cur,node] at lo
  exact absurd lo (by decide)

theorem ChildReady.callback (a : ChildReady s) (res : resumed h l s t) : ChildReady t := by
  obtain ⟨done,go⟩ := res
  have ctrl := done.frame 0x100008 (by unfold Away Outside; decide) (by decide)
  have pos := done.frame 4320 (by unfold Away Outside; decide) (by decide)
  exact ⟨done.base,(congrArg Snapshot.radix done.snapshot).trans a.radix,
    go.hash,go.src,go.len,go.dst,go.pos.trans (a.ctrl.trans pos.symm),
    ctrl.trans (a.ctrl.trans pos.symm)⟩

theorem Reach.childReady (seen : Reach (.owner l) (resumed h l) b y d start ps xs s qs ys)
    (a : ChildReady start) : ChildReady s := by
  induction seen with
  | initial => exact a
  | next prev scan go res get pc ih =>
    exact ((ih.route scan.zone.root go).callback res).reload get

theorem ChildReady.advance (a : ChildReady s) (node : s.getReg .x4 = 0x101040)
    (adv : Advanced (.owner l) s t) : ChildReady t := by
  apply a.move
  · intro r hr
    cases r <;> first | exact absurd hr (by decide) | exact adv.regs _ (by decide)
  intro q lo
  apply adv.keep
  intro eq
  rw [eq,TopSeek.stateAddr,node] at lo
  exact absurd lo (by decide)

theorem ChildReady.insert {P : Word → Prop} (a : ChildReady s)
    (ins : Inserted (.owner l) s t d) (pool : Pool P) (cell : LinkCell P d)
    (node : s.getReg .x4 = (Site.owner l).childFrame b) :
    ChildReady (raised ((Site.owner l).returned t)) := by
  apply a.move
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ins.regs .x2 (by decide)
    · exact ins.regs .x27 (by decide)
    · exact ins.regs .x5 (by decide)
    · exact ins.regs .x10 (by decide)
    · exact ins.regs .x11 (by decide)
    · exact ins.regs .x12 (by decide)
  intro q lo
  apply ins.keepChild node
  · intro eq
    rw [eq] at lo
    have := (pool.link cell).1
    omega
  · intro eq
    rw [eq] at lo
    cases l <;> cases b <;> exact absurd lo (by decide)

end Alias29.U2752.LogHeads.Bucket.Site
