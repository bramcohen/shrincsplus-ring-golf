import SignLogA5ResumeHeap2752

/-! The resumed paid seek consumes the next link of the original bucket.
See SignLogA5RootReload2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.LogRows (record_link OffCursor scanning)
open Stores.Owner.Heap.Seek (HeapKept)
open Stores.OwnerOffer (Snapshot regs Outside)
open Stores.OwnerOffer.Callback (Done Resume Away)
open Alias29.U2752.LogHeads.Append (Chain)
open Alias29.U2752.LogHeads.Scan (selected scratch)
open TopSeek (field Span draw other first)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000

structure RowData (s : MachineState) : Prop where
  paid : s.getReg .x7 = 0
  supplier : Span (draw s) 64
  opposite : Span (other s) 64
  high : 0x101080 ≤ (draw s).toNat
  source : s.getReg .x20 = supply s

structure Restart (d : Height) (s t : MachineState) (x : Word) (xs : List Word) (q : Word) : Prop where
  active : Active d t
  drawEq : draw t = draw s
  step : field t 24 = field s 24
  cursor : field t 28 = x+28
  source : supply t = s.getReg .x20
  chain : Chain t (field t 28) xs q
  ctrl : t.getReg .x3 = 0x100000
  stack : t.getReg .x2 = 0x18d0
  link : t.getMem 0x100000 = (rootTree d).link
  twins : t.getReg .x26 = s.getReg .x26

variable {s t u : MachineState} {d : Height} {x q : Word} {xs : List Word} {a : BitVec 256}

theorem restart (caller : ScanCaller d s) (row : RowData s)
    (run : LogHeads.Scan.Result (scanning d s) u) (off : OffCursor s u)
    (store : u.mem = (s.setWord32 0x10105c ((x+28).truncate 32)).mem)
    (e : Stores.OwnerOffer.Entry x) (used : ∀ p ∈ xs, Stores.OwnerOffer.Entry p)
    (chain : Chain u (Alias29.U2752.LogHeads.Scan.selected u) xs q) (pos : Alias29.U2752.LogHeads.Scan.selected u = x+28)
    (done : Done (rootTree d) (atOffer d u) t a)
    (go : Resume (rootTree d) (atOffer d u) t) :
    Restart d s t x xs q := by
  have keep : HeapKept u t := callbackHeap done
  have node : t.getReg .x4 = 0x101040 :=
    (congrArg Snapshot.node done.snapshot).trans
      ((run.regs .x4 (by unfold scratch; decide)).trans caller.scan.root)
  have parent : t.getReg .x6 = 0x101040 :=
    (congrArg Snapshot.root done.snapshot).trans
      ((run.regs .x6 (by unfold scratch; decide)).trans caller.parent)
  have pass : (regs (atOffer d u)).pass = 0 :=
    (run.regs .x7 (by unfold scratch; decide)).trans row.paid
  have pc := go.pc
  rw [if_pos pass,show (rootTree d).seek = d.seek by cases d <;> rfl] at pc
  have paid : t.getReg .x7 = 0 := (congrArg Snapshot.pass done.snapshot).trans pass
  obtain ⟨cur,step⟩ := cursorStore e store keep
  have cursor : field t 28 = x+28 := by rw [field,node,cur]
  have same : field t 24 = field s 24 := by rw [field,field,node,caller.scan.root,step]
  have base : field t 16 = field s 16 := by
    rw [field,field,node,caller.scan.root,TopSeek.word,TopSeek.word,
      keep _ (by decide),off _ (by decide)]
  have left : draw t = draw s := by rw [draw,draw,same,base]
  have right : other t = other s := by rw [other,other,same,base]
  have src : supply t = s.getReg .x20 := by
    have high := row.high
    have lo : 0x101000 ≤ (draw s).toNat := by omega
    have ne : draw s ≠ 0x101058 := by
      intro eq
      rw [eq] at high
      exact absurd high (by decide)
    rw [row.source,supply,supply,left,same,TopSeek.first,TopSeek.first,keep _ lo,off _ ne]
  have bound := (record_link e).1
  have nz : field t 28 ≠ 0 := by
    rw [cursor]
    intro eq
    rw [eq] at bound
    exact absurd bound (by decide)
  rw [pos] at chain
  refine ⟨⟨pc,node,parent,paid,nz,left.symm ▸ row.supplier,right.symm ▸ row.opposite⟩,
    left,same,cursor,src,?_,go.ctrl,done.base,?_,?_⟩
  · rw [cursor]
    exact keepChain keep chain bound used
  · exact (done.frame 0x100000 (by unfold Away Outside; decide) (by decide)).trans
      ((off _ (by decide)).trans caller.link)
  · exact (congrArg Snapshot.twins done.snapshot).trans
      (run.regs .x26 (by unfold scratch; decide))

theorem Restart.next (f : Restart d s t x xs q) (e : Stores.OwnerOffer.Entry (s.getReg .x20)) :
    ScanCaller d (reload d t) ∧ Chain (reload d t) (Alias29.U2752.LogHeads.Scan.selected (reload d t)) xs q :=
  f.active.scan (by rw [f.source]; exact e) f.chain f.ctrl f.stack f.link

#print axioms restart
#print axioms Restart.next
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload
