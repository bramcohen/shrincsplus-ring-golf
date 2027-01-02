import OwnerLoopExact2752

/-! Continue from matched through the pointer append. The output
prefix keeps its order but re-reads flags changed by the twin scan. -/

namespace Alias29.U2752.OwnerLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
open OwnerMatched (Site shift)
open HT3.Loop (Bounds Fields Keep Live ordinary refresh)
open TopBatch (Items w read small)
open TopBatch.Next (Cursor Ready turns clob)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {b : Word} {r : Nat} {s t u : MachineState} {g : HT3.Loop.Layout}
variable {p m n i j k fuel : Nat} {xs ys zs : Items}

open TopHash

structure Appended (q : Hash) (b : Word) (r : Nat) (s t : MachineState) (n m : Nat) : Prop where
  regs : RegsPreserved HT3.Matched.changed s t
  stored : t.getWord32 (TopCombine.used s) = (slot s).truncate 32
  used : t.getWord32 (s.getReg .x4+52) = (TopCombine.used s+4).truncate 32
  prior : ∃ u, OwnerMatched.Inserted b r s u (q (OwnerMatched.request s)) n m ∧
    RegsPreserved [.x8,.x9] u t ∧ TopCombine.Saved u t (slot s)

/-- Neither of the two pointer writes at use overlaps the packet. -/
private theorem tree_saved {a : BitVec 256} (h : HT3.Matched.Table s n m)
    (ins : OwnerMatched.Inserted b r s u a n m) (room : TopCombine.Room u)
    (save : TopCombine.Saved u t (slot s)) : t.getMem 0x2008 = s.getMem 0x2008 := by
  have lo := h.space.nodeFrame.lo
  have reg := ins.regs .x4 (by decide)
  rw [← reg] at lo
  have pos := room.separate
  have hi := room.frame.2
  have small : MEMORY_BYTES < 2^64 := by decide
  have d : (52 : Word).toNat = 52 := rfl
  have keep (z : Word) (al : z.toNat % 4 = 0) (le : z.toNat < 0x2060) :
      t.getWord32 z = u.getWord32 z := by
    apply save.keep _ al
    · intro eq
      rw [eq] at le; omega
    · intro eq
      rw [eq,BitVec.toNat_add_of_lt (by omega)] at le; omega
  exact (tree (congrArg BitVec.toNat (keep 0x2008 (by decide) (by decide)))
    (congrArg BitVec.toNat (keep 0x200c (by decide) (by decide)))).trans ins.receipt.tree

/-- The ordinary cycle count includes reduction, all twin comparisons,
the six-instruction batch dispatch and both pointer writes. -/
theorem insert (q : Hash) (site : Site b r) (pc : s.pc = loc b r)
    (pair : PairReady s) (h : Bounds g p m) (v : Live g p m n s xs i j) :
    ∃ t k, k ≤ 7*n+2 ∧
      Run q s t 1 (60+(k+6)+HT3.Matched.writeCost s) ∧
      Appended q b r s t n m ∧ Kept g s t ∧
      let ys := refresh t xs (g.a+32*n)
      ((t.pc = loc b (r+85) ∧ Live g p m (n+1) t ys i j) ∨
       (t.pc = loc b (r+127) ∧ Ready g t ys ∧ Fields g p m (n+1) t ∧ ys.length = g.cap)) := by
  obtain ⟨table,_,_⟩ := v.table h
  obtain ⟨u,k,le,seg,ins⟩ := matched q site pc pair table v.cur.ready.ctl.mode
  obtain ⟨used,stop⟩ := cursors table ins
  have frame := ins.regs .x4 (by decide)
  have more : TopCombine.moreSpace u = TopCombine.moreSpace s := by
    rw [TopCombine.moreSpace,used,stop]; rfl
  have room := v.cur.writable
  have valid : TopCombine.Room u :=
    ⟨by rw [frame]; exact room.frame,by rw [used]; exact room.out,
      by rw [frame,used]; exact room.separate⟩
  have use : u.pc = TopCombine.addrAt true (loc b r) 342 := by
    rw [ins.pc,v.cur.ready.ctl.mode,OwnerMatched.destination]
    exact (shift 118).symm
  obtain ⟨t,st,next,regs,save,_,_⟩ := TopCombine.reuse_shared (flow site) use valid
  rw [more] at st next
  rw [ins.slotReg] at save
  have ptr := save.ptr
  have cur := save.cursor
  rw [used] at ptr
  rw [frame,used] at cur
  have reg := ins.regs.trans regs (c := HT3.Matched.changed) (fun _ e => e) (by decide)
  have insertFrame : HT3.Loop.InsertFrame s u :=
    ⟨ins.regs,ins.startEq,ins.endEq,used,beyond table ins⟩
  obtain ⟨kept,old,endEq⟩ := HT3.Loop.unchanged_shared h v insertFrame save
  obtain ⟨_,ready,fields,bound,exit⟩ := HT3.Loop.updated_shared h v
    (TopCombine.addrAt true (loc b r)) next reg ptr cur kept old endEq
  have tail : Run q u t 0 (HT3.Matched.writeCost s) := Run.steps q st
  refine ⟨t,k,le,seg.trans tail,
    ⟨reg,ptr,cur,u,ins,regs,save⟩,⟨kept,tree_saved table ins valid save⟩,?_⟩
  rcases exit with ⟨exit,atNext⟩|⟨exit,full⟩
  · exact .inl ⟨exit.trans at_compare,atNext,fields,bound⟩
  · exact .inr ⟨exit.trans at_filter,ready,fields,full⟩

end Alias29.U2752.OwnerLoop
