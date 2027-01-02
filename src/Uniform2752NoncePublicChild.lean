import Uniform2752NoncePublicWalk
import SignLogA5ChildPair2752

/-! NonceTrackedBoundary2752. -/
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

open Stores.Owner.LogRows (rootTag)
open Uniform2752.JoinLabel (divisor Fits)
open TopHash (modulus residue mid)
open HT3.Matched (Table)
variable {A c : ℕ → ℕ} {a : BitVec 256} {m : ℕ}

open PathWindow.OwnerPair (oldNext atInsert insertAddr)
open TopHash (slot)
open OwnerMatched (request)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count (Ordered)
open TopSeek (loc)
open Issue (Prefix TracePrefix ownerStop)
open Stores.Owner.Heap (Active)
open Stores.Owner.LogRows (Tagged)

variable {L : Finset (Slot h)}
variable {b d : MachineState} {r : ℕ}

theorem ContextFor.publicChild {D : MenuRelation} [MenuMoves D]
    (ctx : ContextFor D h p s t) (ok : Sound A c L s t) (oracle : Hash)
    {g : Hash} (answers : JoinAnswers oracle g p)
    (l : MatchedRow h A c b s j n k r) (z : MatchedRow h A c d t j n k r)
    (child : j = 2 ∨ j = 3) (draw : Drawn c j n)
    (room : endAt s j < limitAt s j) (same : t.getReg .x26 = s.getReg .x26) :
    ∃ u v, PublicWalk oracle g p s t u v 42 ∧ StagedFor D h A c L p j s t u v (oracle (request s)) := by
  have size : 3 < h.count := by cases h <;> decide
  have lo : 1 < j := by rcases child with rfl | rfl <;> decide
  have hi : j < h.count := Nat.lt_of_le_of_lt (by rcases child with rfl | rfl <;> decide : j ≤ 3) size
  have pos := Nat.le_of_lt lo
  have upper := publicRowUpper hi
  have f := ctx.desc
  have other : endAt t j < limitAt t j := by
    rw [f.limits j pos upper,ok.book.frames.finish pos upper]
    exact room
  have op := ok.book.operands l.hit z.hit lo hi draw
  have header := f.left.headers j pos hi
  have eq := op.request ok.book lo hi l.hit.ptr z.hit.ptr
    ((f.right.headers j pos hi).trans header.symm)
    (BitVec.eq_of_toNat_eq (f.right.tree.trans f.left.tree.symm))
  obtain ⟨left,right⟩ := f.childTables ok.book l.hit.ptr z.hit.ptr child room
  obtain ⟨u,path,physicalTrace,one⟩ := childEntry oracle l.layout l.hit.ptr child room l.hit.pc
    (matchReady l.hit l.row lo l.before.ports) left
  obtain ⟨v,path',trace,two⟩ := childEntry g z.layout z.hit.ptr child other z.hit.pc
    (matchReady z.hit z.row lo z.before.ports) right
  have tag : (TopHash.header s).toNat % 4096 = 1536 := by
    rw [TopHash.header,l.hit.ptr,header]
    exact Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.JoinHeaders.residue (Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.JoinHeaders.plan h) hi pos
  rw [eq,answers tag f.left.tree] at two
  have allowed : ownerChecked (.leaf p) (request t) := by
    rw [eq]
    exact joinChecked tag f.left.tree
  have walk : PublicWalk oracle g p s t u v 42 := by
    refine ⟨one.stable,two.stable,⟨42,⟨path,[request s],physicalTrace,by
      intro q hq
      rw [List.mem_singleton] at hq
      rw [hq,← eq]
      exact allowed⟩,le_rfl⟩,42,fun {_} _ => GoodAt.singleton
        (q := request t) ⟨path',trace,?_⟩ (by rw [eq]; exact Ordered.publicJoin tag f.left.tree),le_rfl⟩
    intro query mem
    rw [List.mem_singleton] at mem
    rw [mem]
    exact allowed.1
  obtain ⟨pos,al,_,bound⟩ := one.position
  refine ⟨u,v,walk,one,two,ok.pending one two l.space z.space,
    ⟨ctx.desc.move one.transfer two.transfer,MenuMoves.move ctx.data one.copy two.copy⟩,
    pairedFields one.fields.1 two.fields.1 one.fields.2 two.fields.2 pos two.position.1 al bound op hi,
    one.append (l.active hi),two.append (z.active hi),?_,?_,?_⟩
  · exact two.fresh.low.trans one.fresh.low.symm
  · exact two.fresh.highWord.trans one.fresh.highWord.symm
  · rw [one.regs .x26 (by decide),two.regs .x26 (by decide),same]

#print axioms ContextFor.publicChild
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
