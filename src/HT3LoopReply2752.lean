import HT3LoopRefresh2752

/-! Factor the matched path at ECALL so its continuation can depend
on the actual answer. All twin-scan bounds are for the growing table. -/
namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items)
open TopCombine (loc)
open TopHash
set_option maxRecDepth 7000
set_option maxHeartbeats 1300000

variable {im : Image} {b : Word} {s : MachineState} {g : Layout}
variable {p m n i j : Nat} {xs : Items}

theorem reply (c : Matched.Blocks im b) (pc : s.pc = loc b 240) (pair : PairReady s)
    (h : Bounds g p m) (v : Live g p m n s xs i j) (a : BitVec 256) :
    ∃ t k, Steps im (writeHash (pairState s (loc b 206)) a) k (k+18) t ∧
      k ≤ 7*(g.r+g.cap)+44 ∧ Matched.Appended b s t a n m ∧
      ∃ z ≤ 7*n+8, k = 29+z+Matched.writeCost s := by
  have here : s.pc = loc b 206 + 136 := by rw [pc,loc,loc,BitVec.add_assoc]; rfl
  obtain ⟨table,_,_⟩ := v.table h
  obtain ⟨parse,atStore,parsed⟩ := pair.reply c.hash here a
  obtain ⟨space,pos,md⟩ := table.space.move parsed.toFrame
  have stores := space.steps c.hash atStore
  let r := stored (pairResult s (loc b 206) a) (loc b 206)
  have f : Matched.Fresh s r a n m :=
    Matched.fresh table ⟨_,parsed,pos,parsed.entry space table.fit (md.trans table.modEq) _⟩
  have scan : r.pc = loc b 283 := by
    change loc b 206 + 308 = _
    rw [loc,loc,BitVec.add_assoc]; rfl
  obtain ⟨u,z,twins,le,done⟩ := f.layout.run c.twins scan
  have out := Matched.insert table f done
  obtain ⟨used,stop⟩ := out.cursors table
  have frame := out.regs .x4 (by decide)
  have more : TopCombine.moreSpace u = TopCombine.moreSpace s := by
    rw [TopCombine.moreSpace,used,stop]; rfl
  have room := v.cur.writable
  have valid : TopCombine.Room u :=
    ⟨by rw [frame]; exact room.frame,by rw [used]; exact room.out,
      by rw [frame,used]; exact room.separate⟩
  have use : u.pc = loc b 342 := by rw [out.pc,v.cur.ready.ctl.mode,Matched.destination]; rfl
  obtain ⟨t,st,next,regs,save,x9,x8⟩ := TopCombine.reuse c.batch.combine use valid
  rw [more] at st next
  rw [out.record] at save
  have ptr := save.ptr
  have cur := save.cursor
  rw [used] at ptr x9
  rw [frame,used] at cur
  rw [stop] at x8
  have bound : Matched.writeCost s ≤ 7 := by unfold Matched.writeCost; split <;> decide
  have := v.cur.room
  have := v.limit
  refine ⟨t,29+z+Matched.writeCost s,?_,by omega,
    ⟨next,out.regs.trans regs (fun _ e => e) (by decide),
      x9,x8,ptr,cur,u,out,regs,save⟩,z,le,rfl⟩
  exact (((parse.trans stores).trans twins).trans st).of_eq rfl
    (by change 14+33+z+Matched.writeCost s = _; omega)

#print axioms reply
end Alias29.U2752.HT3.Loop
