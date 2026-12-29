import Uniform2752JoinBatchWalk

/-! Execute owner setup and carry the physical link invariant across
the loop and the final filter, including empty input arrays. -/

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

open HT3.Loop (setup comparisons changed complete freshPtrs addresses)
open TopBatch (completed read_congr Valid)
open TopBatch.Next (preserve)
variable {q : Hash} {blocks cycles : Nat}

open JoinSweep (AtIndex delivered)
open JoinSweep.Physical (Chain Wired Sources walk_chain)
open Signer.Scan.Attached.Route.LowerCall.Physical (Graph)
open Signer.Scan.Attached (Layer)
variable {l : Layer}

theorem linked_start (q : Hash) (site : Site b r) (pc : s.pc = loc b (r+60)) (h : HT3.Loop.Input g p m s)
    (lo : 2 ≤ i) (kids : 2*i+1 < LowerFrames.count l) (idx : AtIndex l i g)
    (prior : g.r = delivered s l i) (graph : Graph l (delivered s l) s) (src : Sources l i s g) :
    ∃ u t ys blocks cycles,
      Steps Signer.image s (setup g) (setup g) u ∧ RegsPreserved TopCombine.scratch s u ∧
      u.mem = (completed s g.f).mem ∧ History q b r g p m g.r (comparisons g) u [] t ys blocks cycles ∧
      Chain l i s t g (g.r+blocks) ys := by
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  have := g.array.2
  have hdr : TopBatch.Meta s g.f := ⟨h.frame,g.frame.2.1,by omega⟩
  obtain ⟨z,prep,combine,_,regZ,memZ,_⟩ := OwnerBatch.internal site pc h.mode hdr (by rw [h.kids]; omega)
  have c := flow site
  obtain ⟨u,st,here,ready,reg,mem,cur⟩ := TopBatch.Next.load_shared c h.initial
    ⟨z,prep,combine.trans (shift 79).symm,regZ,memZ⟩
  have bound := g.left.2.2
  have test : TopCombine.leftMore u = decide (0 < g.m) := by
    rw [TopCombine.leftMore,cur,ready.ctl.limit,BitVec.ult,TopBatch.Next.Layout.row,
      small (by omega),small (by omega)]
    exact decide_eq_decide.mpr (by omega)
  by_cases live : 0 < g.m
  · obtain ⟨v,init,next,e,left,right⟩ := TopCombine.begin_right_shared c here
      (by rw [test,decide_eq_true live]) ready.ctl.kidsSpan
    rw [ready.ctl.kids,show w g.kids + 112 = w (g.kids+112) from bv_ofNat_add _ _,
      TopBatch.word_read,ready.data.rightStart] at right
    have first : Cursor g v [] 0 0 :=
      ⟨ready.move (preserve e) e.mem,h.capacity,live,Nat.zero_le _,left.trans cur,right⟩
    have both := reg.trans e.regs (c := TopCombine.scratch) (fun _ e => e) (fun _ e => e)
    have same := e.mem.trans mem
    have state : Live g p m g.r v [] 0 0 := ⟨first,h.fields both same,le_rfl⟩
    have turns0 : turns g 0 0 = comparisons g := by
      unfold turns comparisons
      rw [Nat.sub_zero,Nat.sub_zero,← Nat.mul_succ,show (g.m-1).succ = g.m by omega]
    obtain ⟨t,ys,blocks,cycles,trace,chain⟩ := walk_chain q site (next.trans at_compare)
      h.toBounds state (Wired.setup lo kids idx graph src same)
      (Chain.setup idx lo kids prior graph same) turns0.le
    rw [setup,if_pos live]
    exact ⟨v,t,ys,blocks,cycles,st.trans init,both,same,trace,chain⟩
  · have jump := TopCombine.end_left_shared c here (by rw [test,decide_eq_false live])
    let v := u.setPC (TopCombine.addrAt true (loc b r) 351)
    have buf : Ready g v [] := ready.move (fun _ _ => rfl) rfl
    have regs : RegsPreserved TopCombine.scratch s v := reg
    obtain ⟨t,ys,blocks,cycles,trace,chain⟩ :=
      (Chain.setup (t := v) idx lo kids prior graph mem).finish site at_filter buf
        (h.fields regs mem) h.toBounds q (comparisons g)
    rw [setup,if_neg live]
    exact ⟨v,t,ys,blocks,cycles,st.trans jump,regs,mem,trace,chain⟩

theorem linked_full (q : Hash) (site : Site b r) (pc : s.pc = loc b (r+60)) (h : HT3.Loop.Input g p m s)
    (lo : 2 ≤ i) (kids : 2*i+1 < LowerFrames.count l) (idx : AtIndex l i g)
    (prior : g.r = delivered s l i) (graph : Graph l (delivered s l) s) (src : Sources l i s g) :
    ∃ t ys blocks cycles, Run q s t blocks cycles ∧
      Batch q b r g p m s t ys blocks cycles ∧ Chain l i s t g (g.r+blocks) ys := by
  obtain ⟨u,t,ys,blocks,cycles,prep,regs,mem,tr,chain⟩ := linked_start q site pc h lo kids idx prior graph src
  have out := tr.post h.toBounds
  have frame : Keep g (completed s g.f) t := fun z valid pkt ne used away =>
    (out.kept.frame z valid pkt ne used away).trans (read_congr mem _)
  have kept := regs.trans out.regs (c := TopCombine.scratch ++ changed) (by decide) (by decide)
  have := h.parent.1
  have := h.parent.2.2
  have := g.frame.2.1
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  have := g.array.2
  have original : u.getMem 0x2008 = s.getMem 0x2008 :=
    tree ((read_congr mem _).trans (complete g s _ ⟨by decide,by decide⟩ (by omega)))
      ((read_congr mem _).trans (complete g s _ ⟨by decide,by decide⟩ (by omega)))
  have path : Run q s t blocks (setup g+cycles) := by
    simpa only [Nat.zero_add] using (Run.steps q prep).trans tr.run
  refine ⟨t,ys,blocks,setup g+cycles,path,⟨out.toResult,kept,
    (kept _ (by decide)).trans h.ports.radix,out.kept.tree.trans original,frame,?_,?_,out.count,
    Nat.add_le_add_left out.bound _,u,cycles,prep,tr,rfl⟩,chain⟩
  · exact (frame _ ⟨by omega,by omega⟩ (by omega) (by omega) (by omega) (by omega)).trans
      h.initial.data.complete
  · exact tr.order le_rfl

#print axioms linked_full
end Alias29.U2752.OwnerLoop
