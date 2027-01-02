import SignLogA5DirectoryReach2752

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

theorem Pending.roomAfter (d : Pending h A c j b s a) : endAt s j < limitAt s j := by
  have := d.child
  have hi : j < 128 := by omega
  have eq : limitAt s j = limitAt b j := congrArg BitVec.toNat (d.unchanged.field hi 8 (.inl rfl))
  simpa [d.unchanged.length hi,eq] using d.room

theorem Pending.cursor (d : Pending h A c j b s a) (helper : HeapOnly s t)
    (save : AtSave h t j (c j)) :
    (committed h t).getMem (framePtr j+24) = b.getMem (framePtr j+24) := by
  have child := d.child
  have loc := Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.frame_nat (j := j) (by omega)
  have off : (4 : Word).toNat = 4 := rfl
  have val : (24 : Word).toNat = 24 := rfl
  have pos : (framePtr j+24).toNat = 0x101000+64*j+24 := by
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega
  have ne : framePtr j+24 ≠ alignToDword (t.getReg .x4+4) := by
    intro eq
    have bad := congrArg BitVec.toNat eq
    rw [pos,save.node,alignToDword_toNat,BitVec.toNat_add_of_lt (by omega)] at bad
    omega
  change (t.setWord32 (t.getReg .x4+4) ((t.getReg .x8+32).truncate 32)).getMem _ = _
  rw [setWord32_eq,MachineState.getMem_setMem_ne ne,helper _ (.inl (by omega)),d.safe _ (by omega)]

structure Finished (h : Height) (A c : ℕ → ℕ) (j : ℕ) (b s u : MachineState)
    (a : BitVec 256) (q : Word) (z : BitVec 32) : Prop where
  pending : Pending h A c j b s a
  link : Linked h s u j q z
  pc : u.pc = h.seek+72
  cursor : u.getMem (framePtr j+24) = b.getMem (framePtr j+24)
  regs : ∀ r : Reg, r ∈ [.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x10,.x11,.x12,.x26,.x27] →
    u.getReg r = s.getReg r

theorem Pending.finish (d : Pending h A c j b s a) (helper : HeapOnly s t)
    (save : AtSave h t j (c j)) (out : Outcome (Alias29.U2752.LogHeads.Append.loaded (appending h s)) t q xs 256)
    (mem : t.mem = (s.setWord32 q z).mem) :
    Finished h A c j b s (committed h t) a q z := by
  have := d.child
  have size : 3 < h.count := by cases h <;> decide
  refine ⟨d,linked d.after.inv (by omega) (by omega) helper save mem,rfl,d.cursor helper save,?_⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  have kept := out.regs r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact kept

theorem Finished.active (d : Finished h A c j b s u a q z)
    (before : Active h b c) (inv : Inventory h u (bump c j 1)) :
    Active h u (bump c j 1) := by
  have now := d.pending.active before
  exact ⟨inv,(d.regs _ (by decide)).trans now.base,(d.regs _ (by decide)).trans now.root,
    (d.regs _ (by decide)).trans now.pass,(d.regs _ (by decide)).trans now.ports.mode,
    (d.regs _ (by decide)).trans now.ports.src,(d.regs _ (by decide)).trans now.ports.bytes,
    (d.regs _ (by decide)).trans now.ports.dst,(d.regs _ (by decide)).trans now.ports.radix⟩

#print axioms Pending.roomAfter
#print axioms Pending.cursor
#print axioms Pending.finish
#print axioms Finished.active
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
