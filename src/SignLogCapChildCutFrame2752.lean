import SignLogCapChildCutData2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Root cut and continuation". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Entry Tree)
open Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair renaming oldNext → ownerOldNext
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {s t : MachineState} {l : Tree} {p : Place} {c : Fin (newCT 0)}
  {j : Nat} {a : BitVec 256} {b : Bool}

theorem PairMemory.frames (same : PairMemory s t) (z : Word)
    (lo : 0x100000 ≤ z.toNat) (hi : z.toNat < 0x104000) : t.getMem z = s.getMem z := by
  have := same.valid.1
  exact same.mem _ (by omega) (by omega)

theorem cutReady (fresh : HT3.Matched.Fresh s (ownerOldNext l t) a j 128)
    (receipt : OwnerMatched.Receipt s (ownerOldNext l t) a)
    (same : PairMemory s t) (ready : ChildReady s) : ChildReady t := by
  have small := same.controls 4320 (by unfold controlAddr; decide)
  have ctrl := same.frames 0x100008 (by decide) (by decide)
  have pos : t.getMem 0x2008 = s.getMem 0x2008 := receipt.tree
  refine ⟨?_,?_,?_,?_,?_,?_,pos.trans (ready.packet.trans small.symm),
    ctrl.trans (ready.ctrl.trans small.symm)⟩
  all_goals rw [cutKept fresh _ (by decide)]
  exacts [ready.stack,ready.radix,ready.hash,ready.src,ready.len,ready.dst]

theorem cutAddress (same : PairMemory s t) (table : HT3.Matched.Table s j 128)
    (node : s.getReg .x4 = (Site.owner l).childFrame b) :
    TopHash.slot s = (Site.owner l).itemPtr t b j := by
  have word := same.frames (s.getReg .x4) (by rw [node]; cases l <;> cases b <;> decide)
    (by rw [node]; cases l <;> cases b <;> decide)
  have count := table.count
  have bound := same.valid.2.1
  rw [itemPtr,← node,TopSeek.first,word]
  change TopHash.slot s = TopHash.start s + _
  apply BitVec.eq_of_toNat_eq
  have fit : (BitVec.ofNat 64 (32*j)).toNat = 32*j := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add_of_lt (by omega),fit,count]

theorem cutParent (same : PairMemory s t) (node : s.getReg .x4 = (Site.owner l).childFrame b)
    (frame : t.getReg .x4 = s.getReg .x4) : Append.parent t = Append.parent s := by
  have al : (s.getReg .x4).toNat % 8 = 0 := by rw [node]; cases l <;> cases b <;> decide
  have fit : (s.getReg .x4).toNat + 64 < 2^64 := by rw [node]; cases l <;> cases b <;> decide
  have mem := same.frames (s.getReg .x4+16) (by rw [node]; cases l <;> cases b <;> decide)
    (by rw [node]; cases l <;> cases b <;> decide)
  rw [StoreSite.parent_bridge s al fit,StoreSite.parent_bridge t (by rw [frame]; exact al)
    (by rw [frame]; exact fit),TopHash.parent,TopHash.parent,frame,mem]

theorem cutRoot (same : PairMemory s t) :
    TopSeek.word t 0x101040 16 = TopSeek.word s 0x101040 16 ∧
    TopSeek.word t 0x101040 24 = TopSeek.word s 0x101040 24 ∧
    TopSeek.word t 0x101040 28 = TopSeek.word s 0x101040 28 := by
  refine ⟨?_,?_,?_⟩ <;>
    rw [TopSeek.word,TopSeek.word,same.frames _ (by decide) (by decide)]

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
