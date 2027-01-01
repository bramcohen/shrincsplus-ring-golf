import SignOwnerHitKeep

/-! A declined first-pass offer restores the root seek and HASH ports.
The next row scan starts at the previously saved partner, even when
that partner is the end of the row. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word loc Kept)
open Lazy (source peer frame_nat)
open Attached.Route (WalkFrame OwnerInputs)
open OwnerOffer
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {h : Height} {s t u v w : MachineState} {i j k n m r : Nat}
  {d : Nat → Nat} {q : Hash} {a : BitVec 256}

structure Restart (h : Height) (s : MachineState) (d : Nat → Nat) : Prop where
  ready : Prepared h s d 0
  pc : s.pc = h.seek
  ptr : s.getReg .x4 = framePtr 1
  pending : ∃ n k, Pending s d 1 n k

theorem Dispatch.restart (r : Dispatch h q s t) (x : RootHit h s d)
    (go : Callback.Resume (treeOf h) (offer h s) t) : Restart h t d := by
  have pass : (regs (offer h s)).pass = 0 := x.ready.active.pass
  have pc := go.pc
  rw [pass,if_pos rfl,tree_seek] at pc
  have snap : regs t = regs s := by
    cases r with
    | empty _ _ _ _ eq => exact eq
    | paid _ _ done => exact done.snapshot
  have base : t.getReg .x2 = 0x18d0 := by
    cases r with
    | empty _ _ _ b => exact b.trans x.ready.active.base
    | paid _ _ done => exact done.base
  have ports : TopHash.Ports t :=
    ⟨go.hash,go.src,go.len,go.dst,(congrArg Snapshot.radix snap).trans x.ready.active.ports.radix⟩
  have v : Active h t d :=
    ⟨r.heap.inventory x.ready.active.toInventory,base,
      (congrArg Snapshot.root snap).trans x.ready.active.root,
      (congrArg Snapshot.pass snap).trans x.ready.active.pass,ports⟩
  obtain ⟨n,k,a⟩ := x.pending
  have high := width h
  exact ⟨⟨v,x.ready.params.keep (fun i hi => r.inputs i (by omega)) (r.inputs _ (by decide)),
    (congrArg Snapshot.last snap).trans x.ready.last,
    fun j lo hi ne => r.heap.phase (by omega) (x.ready.phase j lo hi ne)⟩,
    pc,(congrArg Snapshot.node snap).trans x.ptr,n,k,r.heap.pending a⟩

theorem Restart.run (r : Restart h s d) (q : Hash) :
    ∃ t c, Path h q s t ∧ Outcome h t c := by
  obtain ⟨n,k,a⟩ := r.pending
  have hi : 1 < h.count := by cases h <;> decide
  obtain ⟨u,cost,steps,action⟩ := r.ready.active.restart le_rfl hi r.pc r.ptr (.inl rfl)
    a.step a.drawn.available a.seen a.cursor
  have scan := Path.scan (q := q) steps action
  have endState := (r.ready.except 1).scan action
  rcases action.result with ⟨_,miss⟩|⟨i,_,hit⟩
  · have next := a.drawn.advance miss action.row
    have root : AtRoot h u d (n+1) := ⟨endState.restore (.fresh next),miss.pc,miss.ptr,next⟩
    obtain ⟨t,c,run,out⟩ := root.run q
    exact ⟨t,c,scan.trans run,outcome out⟩
  · have saved := hit.saved action.row
    exact ⟨u,d,scan,.inr ⟨endState.restore (.saved ⟨a.drawn,saved.1.step,saved.2,saved.1.seen⟩),
      hit.pc,hit.ptr,_,_,_,_,action.row,hit,a.drawn⟩⟩

#print axioms Dispatch.restart
#print axioms Restart.run
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
