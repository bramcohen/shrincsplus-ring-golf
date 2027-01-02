import SignLogCapChildCommit2752
import SignLogCapPairCut2752
import SignLogCapInsertionArrival2752

namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 1800000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Entry Tree)
open Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair renaming oldNext → ownerOldNext
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
variable {s t : MachineState} {l : Tree} {p : Place} {c : Fin (newCT 0)}
  {j : Nat} {a : BitVec 256} {b : Bool}

theorem tag128 (a : BitVec 256) : a.toNat % 2^120 % 128 = (rowTag 0 (decoded a)).val := by
  rw [owner_tag,Nat.mod_mod_of_dvd _ (by decide : 128 ∣ 2^120),
    Nat.mod_mod_of_dvd _ (by decide : 128 ∣ 2^64)]

theorem cutKey (table : HT3.Matched.Table s j 128)
    (eq : t.getReg .x16 = TopHash.residue (TopHash.modulus s) (a.extractLsb' 0 64) (TopHash.mid a)) :
    t.getReg .x16 = BitVec.ofNat 64 (rowTag 0 (decoded a)).val := by
  apply BitVec.eq_of_toNat_eq
  rw [eq,table.modEq,TopHash.residue_eq table.fit,tag128,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

theorem cutTag (fresh : HT3.Matched.Fresh s (ownerOldNext l t) a j 128)
    (valid : Entry (TopHash.slot s)) :
    Append.pointer t (TopHash.slot s+24) = BitVec.ofNat 64 (rowTag 0 (decoded a)).val ∧
    Append.pointer t (TopHash.slot s+28) = 0 := by
  obtain ⟨v,_,pos,out⟩ := fresh.saved
  have label := out.label
  have twin := out.twin
  rw [pos,tag128] at label
  rw [pos] at twin
  have same (off : Nat) : Append.pointer t (TopHash.slot s + BitVec.ofNat 64 off) =
      TopSeek.word (ownerOldNext l t) (TopHash.slot s) off :=
    (TopSeek.word_eq_getWord32 valid.2.2 _ _).symm
  constructor
  · rw [show (24 : Word) = BitVec.ofNat 64 24 from rfl,same]
    change (extractWord32 ((ownerOldNext l t).getMem (TopHash.slot s+24)) 0).zeroExtend 64 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),label,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  · rw [show (28 : Word) = BitVec.ofNat 64 28 from rfl,same]
    change (extractWord32 ((ownerOldNext l t).getMem (TopHash.slot s+24)) 1).zeroExtend 64 = _
    rw [twin]; rfl

theorem cutKept (fresh : HT3.Matched.Fresh s (ownerOldNext l t) a j 128)
    (r : Reg) (hr : r ∉ TopHash.clobber) : t.getReg r = s.getReg r := by
  obtain ⟨v,data,_,out⟩ := fresh.saved
  have hk : r ∉ [.x8,.x9,.x16,.x19] := by
    intro h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> exact hr (by decide)
  have ne : Reg.x16 ≠ r := by intro e; subst r; exact hr (by decide)
  have eq := (out.kept r hk).trans (data.regs r hr)
  simpa only [ownerOldNext,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ ne] using eq

theorem cutReg (fresh : HT3.Matched.Fresh s (ownerOldNext l t) a j 128) :
    t.getReg .x8 = TopHash.slot s ∧ Encodes (decoded a) (t.getReg .x13) (t.getReg .x15) ∧
      t.getReg .x4 = s.getReg .x4 ∧ t.getReg .x7 = s.getReg .x7 := by
  refine ⟨fresh.record,?_,fresh.frame,fresh.mode⟩
  change Encodes _ ((ownerOldNext l t).getReg .x13) ((ownerOldNext l t).getReg .x15)
  rw [fresh.low,fresh.highWord]
  exact pairLimbs a

theorem cutControl (a : AtChild l p c s) (mem : ControlMemory s t)
    (ctrl : t.getReg .x3 = s.getReg .x3) (base : t.getReg .x2 = s.getReg .x2)
    (twins : t.getReg .x26 = s.getReg .x26) : AtChild l p c t := by
  refine ⟨ctrl.trans a.ctrl,base.trans a.base,
    (mem _ (by unfold controlAddr; decide)).trans a.link,?_,?_,?_,?_,twins.trans a.twins⟩
  · intro k hk j hj
    have addr := Signer.OfferZero.ptr_nat hk hj
    rw [mem _ (by unfold controlAddr; omega)]
    exact a.table k hk j hj
  · constructor
    · rw [mem _ (by unfold controlAddr; decide)]
      exact a.fields.pos
    · intro i
      rw [mem _ (by fin_cases i <;> unfold controlAddr <;> decide)]
      exact a.fields.digitAt i
  · rw [mem _ (by unfold controlAddr; decide)]
    exact a.carry
  · rw [mem.countEq]
    exact a.more
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Tree)
open Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair renaming oldNext → ownerOldNext
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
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
end

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
