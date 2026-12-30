import SignLogA5ReachInsert2752
import SignLogA5ReachParent2752
import SignLogA5IndexedReturn2752

/-! One diagonal child record at the installed bucket entry. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (JoinHeaders OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.LogRows (rootTag)
open Uniform2752.JoinLabel (divisor Fits)
open TopHash (modulus residue mid)
open HT3.Matched (Table)
variable {A c : ℕ → ℕ} {a : BitVec 256} {m : ℕ}

open PathWindow.OwnerPair (oldNext atInsert insertAddr)
open TopHash (slot)
open OwnerMatched (request)
open TopSeek (loc)
open Issue (Prefix TracePrefix ownerStop)
open Stores.Owner.Heap (Active)
open Stores.Owner.LogRows (Tagged)

variable {L : Finset (Slot h)}
variable {b d : MachineState} {r : ℕ}

open RowWindow (Charge)

theorem MatchCut.stage {x : Paid} (cut : MatchCut x A c L s s j n k r)
    (child : j = 2 ∨ j = 3) :
    ∃ u, Charge x.h s u 1 59 ∧ Staged h A c L x.p j s s u u (x.h (request s)) := by
  have w := cut.both
  obtain ⟨_,_,l,_⟩ := cut.rows
  have op := w.ok.book.operands l.hit l.hit cut.deep cut.hi cut.draw
  obtain ⟨table,_⟩ := w.ctx.desc.childTables w.ok.book l.hit.ptr l.hit.ptr child cut.room
  have pc := l.hit.pc
  rw [← ownerSeek h] at pc
  obtain ⟨u,bill,next,index,fresh,receipt⟩ := PathWindow.OwnerPair.chargedInsert x.h pc
    (matchReady l.hit l.row cut.deep l.before.ports) table
  rw [insertAddr,ownerSeek] at next
  have one : Pending h A c j s u (x.h (request s)) :=
    ⟨l.layout,l.hit.ptr,child,cut.room,next,index.trans (childIndex table.modEq _),fresh,receipt⟩
  obtain ⟨pos,al,_,bound⟩ := one.position
  exact ⟨u,bill,one,one,w.ok.pending one one l.space l.space,
    ⟨w.ctx.desc.move one.transfer one.transfer,w.ctx.data.move one.copy one.copy⟩,
    pairedFields one.fields.1 one.fields.1 one.fields.2 one.fields.2 pos pos al bound op cut.hi,
    one.append (l.active cut.hi),one.append (l.active cut.hi),rfl,rfl,rfl⟩

#print axioms MatchCut.stage
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
