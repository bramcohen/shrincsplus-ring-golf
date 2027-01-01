import SignLogA5IndexedFrame2752

/-! See SignLogA5Indexed2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.LogRows (Buckets)
open Stores.Owner.Heap (headPtr)
open Alias29.U2752.LogHeads (cells cell)
open Alias29.U2752.LogHeads.Append (Chain pointer)
variable {A c e : ℕ → ℕ} {x y q : Word} {xs : List Word}
  {items : Fin 128 → List Word} {ends : Fin 128 → Word}

open Stores.Owner.LogRows (committed appending Tagged)
open Stores.Owner.Heap (Active)
open Alias29.U2752.LogHeads.Append (loaded Outcome clobber)
variable {a : BitVec 256} {z : BitVec 32} {b : MachineState}

open TopSeek (loc)
variable {d e : MachineState} {r : ℕ}

theorem headUpdate (heads : HeadRoom s) (f : Update s u j n) : HeadRoom u := by
  intro i child
  unfold headPtr
  rw [f.field (show i < 128 by omega) 8 (.inl rfl)]
  exact heads i child

theorem Finished.update (f : Finished h A c j b s u a q z) : Update b u j 1 := by
  have hi := f.link.update.bound
  refine ⟨hi,f.link.update.start.trans (f.pending.unchanged.first hi),?_,?_⟩
  · rw [f.link.update.finish,f.pending.unchanged.length hi]
    simp
  · intro x lo lt ne diff
    exact (f.link.update.keep x lo lt ne diff).trans (f.pending.safe x (by omega))

structure IndexedRow (h : Height) (A c : ℕ → ℕ) (b u : MachineState) (j n k : ℕ) : Prop where
  active : Active h u (bump c j 1)
  space : Spacing h u
  pc : u.pc = loc h.seek 18
  ptr : u.getReg .x4 = framePtr j
  row : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row u j n k
  saved : word u (framePtr j) 28 = Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.partner u j n k
  tag : Tagged u (w (A j+32*c j))
  supplier : Level A (bump c j 1) 0 (w (A j+32*c j))
  ctrl : u.getReg .x3 = b.getReg .x3
  link : u.getMem 0x100000 = b.getMem 0x100000
  update : Update b u j 1
  twins : u.getReg .x26 = b.getReg .x26

theorem Finished.resume (f : Finished h A c j b s u a q z) (term : Terminal h A c e j q)
    (row : MatchedRow h A c d b j n k r) (draw : Drawn c j n)
    (inv : Inventory h u (bump c j 1)) :
    IndexedRow h A c b u j n (k+r+1) := by
  have child := term.child
  have size : 3 < h.count := by cases h <;> decide
  have hi : j < h.count := by omega
  have lo : 1 < j := by omega
  have live : c j < bump c j 1 j := by simp [bump]
  have active := f.active (row.active hi) inv
  have saved := row.hit.saved (Deep.rowLink h row.row)
  have addr : At A (bump c j 1) j (w (A j+32*c j)) := ⟨c j,live,rfl⟩
  refine ⟨active,(row.space.update f.pending.unchanged).update f.link.update,f.pc,
    (f.regs _ (by decide)).trans ((f.pending.regs _ (by decide)).trans f.pending.ptr),
    active.row lo.le hi ?_ (drawnBump lo draw).available row.hit.bound,?_,?_,addr.levelZero child,
    (f.regs _ (by decide)).trans (f.pending.regs _ (by decide)),
    (f.link.staticWords _ (by decide)).trans (f.pending.safe _ (by decide)),f.update,
    (f.regs _ (by decide)).trans (f.pending.regs _ (by decide))⟩
  · rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,f.cursor]
    exact saved.1.step
  · have peer : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.peer j n < 128 := by unfold Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.peer; omega
    rw [word,show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,f.cursor,
      Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.partner,Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.record,f.link.update.first peer,f.pending.unchanged.first peer]
    exact saved.2
  · obtain ⟨pos,al,min,max⟩ := f.pending.position
    apply f.link.written.tagged min max al term.align (term.clear lo.le (by omega) live)
    rw [← pos]
    exact f.pending.tagged.1

#print axioms headUpdate
#print axioms Finished.update
#print axioms Finished.resume
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
