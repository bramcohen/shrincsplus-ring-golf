import Top2752ScanUseInitial

/-! From the end of the lazy join to the first comparison or the
empty-output filter. Both exits keep the exact COMPLETE update and
the registers needed by the surrounding recovery turn. -/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

variable {im : Image} {b : Word} {s t u : MachineState} {T : Leaves} {P : Nat}
  {F le re : List Ent} {lx ly : Nat → Ent → Nat × Nat} {cx cy : Nat}
  {Lu Ru : List Nat}

/-- Load the left output range and switch to mode two. -/
theorem CombineStart.load (a : CombineStart T P F le re lx ly cx cy Lu Ru s)
    (c : TopBatch.BatchImage im b) (pc : s.pc = TopCombine.loc b 300) (small : SmallLR F) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = TopCombine.loc b 322 ∧
      CombAt T P F le re lx ly cx cy Lu Ru t F [] ∧
      RegsPreserved TopCombine.scratch s t ∧ t.mem = (TopBatch.completed s (0x92000 + 64 * P)).mem ∧
      t.getReg .x29 = TopBatch.w (outAt (2 * P)) := by
  have lo := a.lo
  have hi := a.hi
  have P8 : P < 824 := by omega
  obtain ⟨t,st,pt,ready,regs,mem,cur⟩ := TopBatch.Next.load c pc a.initial
  have h := a.stored (t := t) mem
  have env : Env t T (P-1) := by
    refine a.env.keep (by omega) (RegsPreserved.ports regs (by decide))
      (fun p _ hp => completion_mem P8 mem p (by omega)) ?_
      ((completion_mem P8 mem 0x2008 (by simp; omega)).trans a.env.tree)
    intro i _ h1 h2 off ho
    have := frame_nat h2 (show off < 64 by simp at ho; omega)
    exact completion_mem P8 mem _ (by simp at ho; omega)
  exact ⟨t,st,pt,⟨(regs .x4 (by decide)).trans a.frame,ready.ctl.mode,ready.ctl.kids,
    ready.ctl.limit,env,h.st,h.node,List.prefix_refl _,a.bound,h.head,h.kl,h.kr,trivial,
    h.empty,by simp,Nat.zero_le _,small⟩,regs,mem,cur⟩

/-- A nonempty left output starts row zero at PC 324 even if the
right output is empty. With no rows, go directly to PC 351. -/
theorem CombineStart.enter (a : CombineStart T P F le re lx ly cx cy Lu Ru s)
    (c : TopBatch.BatchImage im b) (pc : s.pc = TopCombine.loc b 300) (small : SmallLR F) :
    ∃ t k, Steps im s k k t ∧ CombAt T P F le re lx ly cx cy Lu Ru t F [] ∧
      RegsPreserved TopCombine.scratch s t ∧ t.mem = (TopBatch.completed s (0x92000 + 64 * P)).mem ∧
      t.getReg .x29 = TopBatch.w (outAt (2 * P)) ∧
      ((k = 10 ∧ t.pc = TopCombine.loc b 351 ∧ Lu = [] ∧ pairsB P le re Lu Ru = []) ∨
       (k = 11 ∧ t.pc = TopCombine.loc b 324 ∧ 0 < Lu.length ∧
        t.getReg .x31 = TopBatch.w (outAt (2 * P + 1)) ∧
        pairsB P le re Lu Ru = pairsFrom P le re Lu Ru 0 0)) := by
  obtain ⟨u,st,here,h,reg,mem,cur⟩ := a.load c pc small
  have ready := h.ready a.lo a.hi
  have test : TopCombine.leftMore u = decide (0 < Lu.length) := by
    have bound := (out_facts (2 * P) (by have := a.hi; omega)).2.2.2.1
    have := h.kl.size
    rw [TopCombine.leftMore,cur,h.limit,BitVec.ult,TopBatch.small (by omega),
      TopBatch.small (by omega)]
    exact decide_eq_decide.mpr (by omega)
  by_cases live : 0 < Lu.length
  · obtain ⟨v,init,next,e,left,right⟩ := TopCombine.begin_right c.combine here
      (by rw [test,decide_eq_true live]) ready.ctl.kidsSpan
    have read : TopBatch.read u (0x92000 + 128 * P + 112) = outAt (2 * P + 1) :=
      ready.data.rightStart
    rw [h.kids,show TopBatch.w (0x92000 + 128 * P) + 112 = TopBatch.w (0x92000 + 128 * P + 112)
      from bv_ofNat_add _ _,TopBatch.word_read,read] at right
    exact ⟨v,11,st.trans init,h.keep e.mem (TopBatch.Next.preserve e),
      reg.trans e.regs (fun _ x => x) (fun _ x => x),e.mem.trans mem,left.trans cur,
      .inr ⟨rfl,next,live,right,pairs_start live⟩⟩
  · have jump := TopCombine.end_left c.combine here (by rw [test,decide_eq_false live])
    let v := u.setPC (TopCombine.loc b 351)
    have nil : Lu = [] := List.length_eq_zero_iff.mp (by omega)
    have next := h.keep (t := v) rfl (fun _ _ => rfl)
    exact ⟨v,10,st.trans jump,next,reg,mem,cur,
      .inl ⟨rfl,rfl,nil,by rw [nil,pairs_nil]⟩⟩

#print axioms CombineStart.load
#print axioms CombineStart.enter
end Alias29.U2752.Top.Mem
