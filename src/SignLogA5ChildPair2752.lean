import SignLogA5ChildKeep2752

/-! See SignLogA5PendingChild2752.md. -/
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
open TopSeek (loc)
open Issue (Prefix TracePrefix ownerStop)
open Stores.Owner.Heap (Active)
open Stores.Owner.LogRows (Tagged)

variable {L : Finset (Slot h)}
variable {b d : MachineState} {r : ℕ}

structure Staged (h : Height) (A c : ℕ → ℕ) (L : Finset (Slot h)) (p : Place)
    (j : ℕ) (s t u v : MachineState) (a : BitVec 256) : Prop where
  left : Pending h A c j s u a
  right : Pending h A c j t v a
  sound : Sound A c L u v
  context : Context h p u v
  cell : Cell A (bump c j 1) L u v j (A j+32*c j)
  first : AtAppend h c u j (childTag a)
  second : AtAppend h c v j (childTag a)
  low : v.getReg .x13 = u.getReg .x13
  high : v.getReg .x15 = u.getReg .x15
  twins : v.getReg .x26 = u.getReg .x26

theorem Context.childPair (ctx : Context h p s t) (ok : Sound A c L s t) (oracle : Hash)
    (l : MatchedRow h A c b s j n k r) (z : MatchedRow h A c d t j n k r)
    (child : j = 2 ∨ j = 3) (draw : Drawn c j n)
    (room : endAt s j < limitAt s j) (same : t.getReg .x26 = s.getReg .x26) :
    ∃ u v, OwnerWalk oracle p s t u v 42 ∧ GoodBlocks oracle ownerStop (.leaf p) s u 42 1 ∧
      Staged h A c L p j s t u v (oracle (request s)) := by
  have size : 3 < h.count := by cases h <;> decide
  have lo : 1 < j := by omega
  have hi : j < h.count := by omega
  have f := ctx.desc
  have other : endAt t j < limitAt t j := by
    rw [f.limits j (by omega) (by omega),ok.book.frames.finish (by omega : 1 ≤ j) (by omega)]
    exact room
  have op := ok.book.operands l.hit z.hit lo hi draw
  have header := f.left.headers j (by omega) hi
  have eq := op.request ok.book lo hi l.hit.ptr z.hit.ptr
    ((f.right.headers j (by omega) hi).trans header.symm)
    (BitVec.eq_of_toNat_eq (f.right.tree.trans f.left.tree.symm))
  obtain ⟨left,right⟩ := f.childTables ok.book l.hit.ptr z.hit.ptr child room
  obtain ⟨u,path,physicalTrace,one⟩ := childEntry oracle l.layout l.hit.ptr child room l.hit.pc
    (matchReady l.hit l.row lo l.before.ports) left
  obtain ⟨v,path',trace,two⟩ := childEntry oracle z.layout z.hit.ptr child other z.hit.pc
    (matchReady z.hit z.row lo z.before.ports) right
  rw [eq] at two
  have allowed : permitted (.leaf p) (request t) := by
    rw [eq]
    refine joinAllowed ?_ f.left.tree
    rw [TopHash.header,l.hit.ptr,header]
    exact Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.JoinHeaders.residue (Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.JoinHeaders.plan h) hi (by omega)
  have physical : GoodBlocks oracle ownerStop (.leaf p) s u 42 1 :=
    GoodBlocks.singleton path physicalTrace (eq ▸ allowed)
  have model : GoodBlocks oracle ownerStop (.leaf p) t v 42 1 :=
    GoodBlocks.singleton path' trace allowed
  have walk : OwnerWalk oracle p s t u v 42 :=
    ⟨one.stable,two.stable,⟨42,physical.good,le_rfl⟩,42,model.good,le_rfl⟩
  obtain ⟨pos,al,_,bound⟩ := one.position
  refine ⟨u,v,walk,physical,one,two,ok.pending one two l.space z.space,
    ⟨ctx.desc.move one.transfer two.transfer,ctx.data.move one.copy two.copy⟩,
    pairedFields one.fields.1 two.fields.1 one.fields.2 two.fields.2 pos two.position.1 al bound op hi,
    one.append (l.active hi),two.append (z.active hi),?_,?_,?_⟩
  · exact two.fresh.low.trans one.fresh.low.symm
  · exact two.fresh.highWord.trans one.fresh.highWord.symm
  · rw [one.regs .x26 (by decide),two.regs .x26 (by decide),same]

#print axioms Context.childPair
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
