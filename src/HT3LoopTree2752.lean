import HT3LoopTurn2752

/-! Keep the tree word inside the HASH packet from the initial
COMPLETE write through every comparison, insertion and filter. -/
namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items)
open TopCombine (loc)
open Signer.Scan.Attached.Route.LowerCall.Batch (mem_of_halves)
set_option maxRecDepth 8500
set_option maxHeartbeats 1500000

variable {im : Image} {b : Word} {s t u : MachineState} {g : Layout}
variable {p m n i j k : Nat} {xs ys : Items} {c : ExecCost}

open TopHash (start slot)
variable {a : BitVec 256}

private theorem inserted_tree (h : Matched.Table s n m) (out : Matched.Inserted b s t a n m) :
    t.getMem 0x2008 = s.getMem 0x2008 := by
  obtain ⟨v,f,done⟩ := out.scan
  obtain ⟨r,data,pos,e⟩ := f.saved
  obtain ⟨y,result,_,mem⟩ := done.scan
  have tree : (0x2008 : Word).toNat = 0x2008 := rfl
  have lo := h.space.nodeFrame.lo
  have base := h.before
  have count := h.count
  have upper := h.space.dest.hi
  have small : MEMORY_BYTES < 2^64 := by decide
  have diff (p : Word) (ge : (start s).toNat ≤ p.toNat) (le : p.toNat ≤ (slot s).toNat) :
      0x2008 ≠ p + 24 := by
    intro eq
    have width : (24 : Word).toNat = 24 := rfl
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at tree
    omega
  rw [mem _ (by rw [f.frame]; exact ne_of_apply_ne BitVec.toNat (by omega))]
  have orig : v.getMem 0x2008 = s.getMem 0x2008 := by
    rw [e.mem _ (by rw [pos]; omega),data.tree]
  rcases result with ⟨_,_,same⟩ | ⟨k,lt,_,_,_,mark⟩
  · rw [same,orig]
  · have addr := f.layout.slot_bound lt
    rw [f.cursor] at addr
    rw [mark,f.record,if_neg (diff _ (by omega) le_rfl),if_neg (diff _ (by omega) (by omega)),orig]

private theorem appended_tree (h : Bounds g p m) (v : Live g p m n s xs i j)
    (out : Matched.Appended b s t a n m) : t.getMem 0x2008 = s.getMem 0x2008 := by
  obtain ⟨u,ins,_,saved⟩ := out.prior
  have table := (v.table h).1
  have lo := table.space.nodeFrame.lo
  have hi := table.space.nodeFrame.hi
  have small : MEMORY_BYTES < 2^64 := by decide
  have sep := v.cur.writable.separate
  have keep (q : Word) (low : q.toNat < 0x2060) (al : q.toNat % 4 = 0) :
      t.getWord32 q = u.getWord32 q := by
    apply saved.keep q al
    · rw [(ins.cursors table).1]
      exact ne_of_apply_ne BitVec.toNat (by omega)
    · rw [ins.regs .x4 (by decide)]
      have width : (52 : Word).toNat = 52 := rfl
      exact ne_of_apply_ne BitVec.toNat (by rw [BitVec.toNat_add_of_lt (by omega)]; omega)
  refine Eq.trans (b := u.getMem 0x2008) ?_ (inserted_tree table ins)
  refine mem_of_halves ⟨by decide,by decide⟩ ?_ ?_
  · exact congrArg BitVec.toNat (keep 0x2008 (by decide) (by decide))
  · exact congrArg BitVec.toNat (keep 0x200c (by decide) (by decide))

theorem History.tree (tr : History im b g p m n s xs t ys c)
    (code : Matched.Blocks im b) (h : Bounds g p m) :
    t.getMem 0x2008 = s.getMem 0x2008 := by
  induction tr with
  | finish _ _ _ _ done =>
    have := h.parent.1
    have := h.parent.2.2
    have := g.frame.2.2
    have := g.children.2
    have := g.slots.2
    have : (0x2008 : Word).toNat = 0x2008 := rfl
    exact done.mem _ (by omega) (by omega)
  | turn pc v run a rest ih => exact ih.trans (turn_tree code h pc v run a rest)
  | insert _ v _ _ _ _ saved _ _ ih => exact ih.trans (appended_tree h v saved)

theorem Batch.tree (batch : Batch im b g p m s t ys c)
    (code : Matched.Blocks im b) (pc : s.pc = loc b 300) (h : Input g p m s) :
    t.getMem 0x2008 = s.getMem 0x2008 := by
  obtain ⟨u,_,st,tr,_⟩ := batch.trace
  obtain ⟨v,setupRun,_,mem,_⟩ := begin_batch code pc h
  have same : u = v := by
    have e := congrArg (evalWithAnswerFn (fun _ => 0))
      ((st.execute 0).symm.trans (setupRun.execute 0))
    rw [show Riscv.execute im 0 u = pure _ from rfl,show Riscv.execute im 0 v = pure _ from rfl,
      map_pure,map_pure] at e
    exact congrArg Execution.state e
  subst v
  have := h.parent.1
  have := h.parent.2.2
  have := g.frame.2.1
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  have := g.array.2
  have : (0x2008 : Word).toNat = 0x2008 := rfl
  refine ((tr.tree code h.toBounds).trans (congrFun mem _)).trans ?_
  exact TopBatch.mem_other _ _ (n := g.f+44) ⟨by omega,by omega⟩ _ (by omega)

#print axioms History.tree
#print axioms Batch.tree
end Alias29.U2752.HT3.Loop
