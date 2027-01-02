import Uniform2752NoncePublicBucket
import SignLogA5BucketReach2752

/-! NonceTrackedBoundary2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.LogRows (OffCursor off_frames)
open Stores.Owner.Heap (PairedInventory)

open Alias29.U2752.LogHeads.Append (Chain pointer)
open Alias29.U2752.LogHeads.Scan (selected saved cur)
open Uniform2752.Digest (Place)
open TopSeek (Span field stateAddr incWord Write)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {s t u v : MachineState} {d : Height} {c : ℕ → ℕ} {q : Word} {xs : List Word}

theorem publicReload (h : Hash) (p : Place) (l : Active d s) (r : Active d t) (oracle : Hash := h) :
    PublicWalk h oracle p s t (reload d s) (reload d t) 19 := by
  have keep (x : MachineState) : HeapOnly x (reload d x) := fun _ _ => rfl
  exact PublicWalk.ordinary h oracle p (keep s).stable (keep t).stable l.run.1 r.run.1 le_rfl le_rfl
    (by rw [l.run.2]; cases d <;> decide) (r.run.2.trans l.run.2.symm)

theorem publicEmptyWalk (h : Hash) (p : Place) (inv : PairedInventory d c s t)
    (pc : s.pc = d.seek+204) (pc' : t.pc = d.seek+204)
    (node : s.getReg .x4 = 0x101040) (node' : t.getReg .x4 = 0x101040)
    (same : t.getReg .x13 = s.getReg .x13) (oracle : Hash := h) :
    ∃ u v, PublicWalk h oracle p s t u v 4 ∧ PairedInventory d c u v ∧ u.pc = d.seek ∧ v.pc = d.seek ∧
      Write s u (incWord s) ∧ Write t v (incWord t) ∧ field v 24 = field u 24 ∧
      field u 28 = 0 ∧ field v 28 = 0 := by
  obtain ⟨u,left,lu,a,_⟩ := advance pc node
  obtain ⟨v,right,rv,b,_⟩ := advance pc' node'
  obtain ⟨f,i,zero⟩ := advanced node a
  obtain ⟨g,j,zero'⟩ := advanced node' b
  exact ⟨u,v,PublicWalk.ordinary h oracle p (cursorStable f) (cursorStable g) left right le_rfl le_rfl
    (by rw [lu]; cases d <;> decide) (rv.trans lu.symm),off_frames f g inv,lu,rv,
    a,b,by rw [j,i,same],zero,zero'⟩

#print axioms publicReload
#print axioms publicEmptyWalk
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Stores.Owner (Height)
open Stores.Owner.Heap (PairedInventory)
open Stores.OwnerOffer (query)
open Stores.OwnerOffer.Callback (Done Resume)
open Alias29.U2752.LogHeads.Scan (scratch)
open TopSeek (field Write incWord)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {x : Paid} {d : Height} {c : ℕ → ℕ} {q : Word} {s t u v : MachineState}

theorem BucketState.publicEmpty (st : BucketState d c s t [] q)
    (scan : RootScan x.h x.p d c s t u v [] q) (oracle : Hash := x.h) :
    ∃ i j, PublicWalk x.h oracle x.p u v i j 4 ∧ Moved d c u v i j := by
  have pc : u.pc = d.seek+204 := scan.pc.trans (if_pos rfl)
  have node : u.getReg .x4 = 0x101040 :=
    (scan.out.left.regs .x4 (by unfold scratch; decide)).trans st.left.caller.scan.root
  have node' : v.getReg .x4 = 0x101040 :=
    (scan.out.right.regs .x4 (by unfold scratch; decide)).trans st.right.caller.scan.root
  have same : v.getReg .x13 = u.getReg .x13 := by
    rw [scan.out.left.regs .x13 (by unfold scratch; decide),
      scan.out.right.regs .x13 (by unfold scratch; decide)]
    exact st.right.step.trans (st.step.trans st.left.step.symm)
  obtain ⟨i,j,walk,inv,a,b,f,g,e,z,w⟩ :=
    publicEmptyWalk x.h x.p scan.frames pc (scan.out.pc.trans pc) node node' same oracle
  exact ⟨i,j,walk,inv,a,b,f,g,e,z,w⟩

#print axioms BucketState.publicEmpty
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Heap (PairedInventory)
open Stores.Owner.Heap.Seek (HeapKept)
open Stores.Owner.LogRows (scanning OffCursor)
open Stores.OwnerOffer (Tree regs count)
open Stores.OwnerOffer.Callback (Done Resume)
open Alias29.U2752.LogHeads.Append (Chain)
open Alias29.U2752.LogHeads.Scan (selected)
open PathWire (Occupied)
open TopSeek (field side)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000

variable {s t u v i j : MachineState} {d : Height} {c : ℕ → ℕ} {xs : List Word}
  {p q : Word} {h : Hash} {place : Place} {a b : BitVec 256}

theorem BucketState.publicNext (st : BucketState d c s t (p::xs) q)
    (scan : RootScan h place d c s t u v (p::xs) q)
    (dl : Done (rootTree d) (atOffer d u) i a) (dr : Done (rootTree d) (atOffer d v) j b)
    (gl : Resume (rootTree d) (atOffer d u) i) (gr : Resume (rootTree d) (atOffer d v) j) (oracle : Hash := h) :
    field (reload d i) 24 = field s 24 ∧
    PublicWalk h oracle place i j (reload d i) (reload d j) 19 ∧
    (reload d i).getReg .x20 = s.getReg .x20 ∧
    BucketState d c (reload d i) (reload d j) xs q := by
  have root := st.left.caller.scan.root
  have off : OffCursor s u ∧ OffCursor t v := scan.out.off root
  obtain ⟨_,_,lu,rv⟩ := scan.out.next p xs rfl
  have lmem : u.mem = (s.setWord32 0x10105c ((p+28).truncate 32)).mem := by
    have addr : LogHeads.Scan.cur (scanning d s) = 0x10105c := by
      change s.getReg .x4 + 28 = _
      rw [root]; rfl
    rw [addr] at lu
    exact lu
  have rmem : v.mem = (t.setWord32 0x10105c ((p+28).truncate 32)).mem := by
    have addr : LogHeads.Scan.cur (scanning d s) = 0x10105c := by
      change s.getReg .x4 + 28 = _
      rw [root]; rfl
    rw [addr] at rv
    exact rv
  obtain ⟨lp,rp,lc,rc⟩ := scan.tail p xs rfl
  have entry := (st.live p (by simp)).entry st.inv.left
  have used : ∀ y ∈ xs, Stores.OwnerOffer.Entry y :=
    fun y hy => (st.live y (by simp [hy])).entry st.inv.left
  have first := restart st.left.caller st.left.row scan.out.left off.1 lmem entry used lc lp dl gl
  have second := restart st.right.caller st.right.row scan.out.right off.2 rmem entry used rc rp dr gr
  have supplier := st.drawn.entry st.inv.left
  obtain ⟨l,chain⟩ := first.lane st.left supplier
  obtain ⟨r,other⟩ := second.lane st.right (by rw [st.source]; exact supplier)
  have left : HeapKept u (reload d i) := callbackHeap dl
  have right : HeapKept v (reload d j) := callbackHeap dr
  have src : (reload d i).getReg .x20 = s.getReg .x20 := first.source
  have src' : (reload d j).getReg .x20 = t.getReg .x20 := second.source
  refine ⟨first.step,publicReload h place first.active second.active oracle,src,keepInventory left right scan.frames,l,r,chain,other,
    ?_,?_,src'.trans (st.source.trans src.symm),second.step.trans (st.step.trans first.step.symm),
    second.twins.trans (st.twins.trans first.twins.symm),resumedPositive dl gl⟩
  · rw [src]
    exact (keepOccupied left).mpr (cursorLive off.1 st.drawn)
  · exact fun x hx => (keepOccupied left).mpr (scan.live x (by simp [hx]))

#print axioms BucketState.publicNext
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload
