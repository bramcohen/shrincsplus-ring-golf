import SignLogA5MatchWalk2752

/-! See SignLogA5MatchResume2752.md. -/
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

open Alias29.U2752.LogHeap.Logical (Stored TwinSpec)
open HT3.Matched (old equal)
open Stores.Owner.Heap (slot_eq)
variable {h : Height} {s t u v : MachineState} {A c : ℕ → ℕ} {L : Finset (Slot h)}
  {j n i m : ℕ} {a : BitVec 256} {p q : Option ℕ}

open Stores.Owner.Heap (Active width)
open TopSeek (word loc)
variable {b : MachineState} {k r : ℕ}

theorem WriteAt.active (d : WriteAt h A c j s u a m p) (before : Active h s c) :
    Active h u (bump c j 1) := by
  have := d.lo
  have := d.hi
  have keep := d.out.regs
  exact ⟨before.toInventory.append d.update (by omega) (by omega) d.room,
    (keep _ (by decide)).trans before.base,(keep _ (by decide)).trans before.root,
    (keep _ (by decide)).trans before.pass,(keep _ (by decide)).trans before.ports.mode,
    (keep _ (by decide)).trans before.ports.src,(keep _ (by decide)).trans before.ports.bytes,
    (keep _ (by decide)).trans before.ports.dst,(keep _ (by decide)).trans before.ports.radix⟩

theorem WriteAt.spacing (d : WriteAt h A c j s u a m p) (before : Spacing h s) :
    Spacing h u := by
  have := width h
  apply before.move
  intro i lo hi
  exact ⟨congrArg BitVec.toNat (d.update.first (show i < 128 by omega)),
    congrArg BitVec.toNat (d.update.field (show i < 128 by omega) 8 (.inl rfl))⟩

theorem WriteAt.packed (d : WriteAt h A c j s u a m p) :
    u.getMem (framePtr j+24) = s.getMem (framePtr j+24) := by
  have := width h
  have := d.hi
  have frame := Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.frame_nat (j := j) (by omega)
  have val : (24 : Word).toNat = 24 := rfl
  have eq : (framePtr j+24).toNat = 0x101000+64*j+24 := by
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega
  exact d.frame _ (by omega) (by omega) (by simp)

theorem drawnBump (lo : 1 < j) (old : Drawn c j n) : Drawn (bump c j 1) j n := by
  constructor
  · rw [bump,if_neg (by unfold Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.source; omega),old.fromCount]
  · rw [bump,if_neg (by unfold Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.peer; omega),old.otherCount]

structure Returned (h : Height) (A c : ℕ → ℕ) (s u : MachineState) (j n k : ℕ) : Prop where
  active : Active h u (bump c j 1)
  space : Spacing h u
  pc : u.pc = loc h.seek 18
  ptr : u.getReg .x4 = framePtr j
  row : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row u j n k
  saved : word u (framePtr j) 28 = Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.partner u j n k
  update : Update s u j 1
  copy : KeptCopy s u
  tree : u.getMem 0x2008 = s.getMem 0x2008
  link : u.getMem 0x100000 = s.getMem 0x100000
  write : ∃ a m p, WriteAt h A c j s u a m p

theorem WriteAt.returned (d : WriteAt h A c j s u a m p) (before : Active h s c)
    (space : Spacing h s) (pc : u.pc = loc h.seek 18) (draw : Drawn c j n)
    (row : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row b j n k) (hit : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Hit h (Deep.linked h b) s j n k r) :
    Returned h A c s u j n (k+r+1) := by
  have := width h
  have := d.hi
  have saved := hit.saved (Deep.rowLink h row)
  have active := d.active before
  refine ⟨active,d.spacing space,pc,d.out.x4.trans d.ptr,
    active.row (Nat.le_of_lt d.lo) d.hi ?_ (drawnBump d.lo draw).available hit.bound,
    ?_,d.update,d.copy,d.out.tree,d.safe _ (by decide),⟨_,_,_,d⟩⟩
  · rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,d.packed]
    exact saved.1.step
  · rw [word,show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,d.packed,
      Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.partner,Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.record,d.update.first (by unfold Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.peer; omega)]
    exact saved.2

#print axioms WriteAt.active
#print axioms WriteAt.spacing
#print axioms WriteAt.packed
#print axioms drawnBump
#print axioms WriteAt.returned
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
