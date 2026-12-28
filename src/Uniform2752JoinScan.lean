import Uniform2752JoinExtend
import OwnerLoopInsert2752

/-! Strengthen the actual matched path with a conditional frame for
the no-twin case. Keep the intermediate state before USE writes the
output pointer, so the saved record can be inspected separately. -/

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

open OracleComp OracleSpec

theorem scan_exact (q : Hash) (site : Site b r) (pc : s.pc = loc b r)
    (pair : PairReady s) (h : HT3.Matched.Table s n m) (mode : s.getReg .x7 = 2) :
    ∃ t k, k ≤ 7*n+2 ∧ Run q s t 1 (60+(k+6)) ∧
      OwnerMatched.Inserted b r s t (q (OwnerMatched.request s)) n m ∧
      ((∀ j < n, ¬ HT3.Matched.equal s (q (OwnerMatched.request s)) j) → JoinExtend.Kept s t) := by
  have call := pair.call_shared site.pair (pc.trans OwnerMatched.at_entry.symm)
  let y := pairState s (OwnerMatched.origin b r)
  obtain ⟨u,run,next,f,receipt⟩ := OwnerMatched.reply site pc pair h (q (OwnerMatched.request s))
  obtain ⟨t,k,tailScan,bound,stop⟩ := OwnerMatched.scan site next f.layout
  rw [f.mode] at tailScan
  have st := run.trans tailScan
  have out := OwnerMatched.insert h f receipt stop
  rw [mode,show TopTwins.charge 2 = 6 by decide] at st
  have one : (hashInput y).blocks = 1 := by rw [show hashInput y = _ from call.input]; rfl
  have tail : FixedSegment Signer.image q (Eq t) y 1 (47+(k+6)+0) := by
    rw [← one,← Nat.add_zero (hashInput y).blocks]
    refine .hash call.op call.ports.mode call.valid ?_
    rw [show hashInput y = _ from call.input]
    exact .steps st (.next rfl)
  refine ⟨t,k,bound,⟨?_,by omega,?_,?_⟩,out,JoinExtend.preserve h f stop⟩
  · rw [show 60+(k+6) = 13+(47+(k+6)+0) by omega]
    exact .steps call.prep tail
  · intro fuel
    rw [show fuel+(60+(k+6)-17*1) = fuel+(29+(k+6))+1+13 by omega,
      call.prep.execute,evalWithAnswerFn_map,execute_hash _ call.op call.ports.mode call.valid,
      evalWithAnswerFn_bind,evalWithAnswerFn_map,call.input]
    change ((evalWithAnswerFn q (Riscv.execute Signer.image (fuel+(29+(k+6)))
      (writeHash y (q (OwnerMatched.request s))))).charge 130 1).charge 13 0 = _
    rw [st.execute,evalWithAnswerFn_map]
    simp only [charge_charge]
    congr 1
    omega
  · intro R steps hash join
    have asked := hash call.op call.ports.mode call.valid one
    rw [call.input] at asked
    exact join (steps call.prep) (join asked (steps st))

/-- Neither of the two pointer writes at use overlaps the packet. -/
private theorem append_tree {a : BitVec 256} (h : HT3.Matched.Table s n m)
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
theorem append_exact (q : Hash) (site : Site b r) (pc : s.pc = loc b r)
    (pair : PairReady s) (h : Bounds g p m) (v : Live g p m n s xs i j) :
    ∃ t k, k ≤ 7*n+2 ∧
      Run q s t 1 (60+(k+6)+HT3.Matched.writeCost s) ∧
      Appended q b r s t n m ∧ Kept g s t ∧
      (∃ u, OwnerMatched.Inserted b r s u (q (OwnerMatched.request s)) n m ∧
        TopCombine.Saved u t (slot s) ∧
        ((∀ j < n, ¬ HT3.Matched.equal s (q (OwnerMatched.request s)) j) → JoinExtend.Kept s u)) ∧
      let ys := refresh t xs (g.a+32*n)
      ((t.pc = loc b (r+85) ∧ Live g p m (n+1) t ys i j) ∨
       (t.pc = loc b (r+127) ∧ Ready g t ys ∧ Fields g p m (n+1) t ∧ ys.length = g.cap)) := by
  obtain ⟨table,_,_⟩ := v.table h
  obtain ⟨u,k,le,seg,ins,preserve⟩ := scan_exact q site pc pair table v.cur.ready.ctl.mode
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
    ⟨reg,ptr,cur,u,ins,regs,save⟩,⟨kept,append_tree table ins valid save⟩,⟨u,ins,save,preserve⟩,?_⟩
  rcases exit with ⟨exit,atNext⟩|⟨exit,full⟩
  · exact .inl ⟨exit.trans at_compare,atNext,fields,bound⟩
  · exact .inr ⟨exit.trans at_filter,ready,fields,full⟩

#print axioms scan_exact
#print axioms append_exact
end Alias29.U2752.OwnerLoop
