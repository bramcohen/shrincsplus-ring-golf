import Uniform2752JoinCarry
import OwnerLoopFull2752

/-! Run setup and replay with a physical record invariant, including
the empty-left path which jumps directly to the filter. -/

namespace Alias29.U2752.OwnerLoop.Clean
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

open JoinAction (Model Inputs Located Position)
open JoinLive (Walk Config Wire)
open JoinBand (Stored)
open Uniform2752.JoinStore (cells refs)
open Uniform2752.JoinBatch (Points)
open Uniform2752.JoinPackets (Body)
noncomputable section
local instance cleanEq : DecidableEq Body := Classical.typeDecidableEq _

variable {a : Model g}

private theorem initialized (data : Inputs a s) (left : Located g a.left)
    (right : Located g a.right) (mem : u.mem = (completed s g.f).mem) : Inputs a u := by
  have := g.frame.2.2
  have := g.children.2
  obtain ⟨al,sep⟩ := g.slots
  have := g.array.2
  apply data.move left right
  · intro z hz v
    exact (read_congr mem _).trans (complete _ _ _ v (by omega))
  · intro i hi off ho
    exact (read_congr mem _).trans (complete _ _ _ ⟨by omega,by omega⟩ (by omega))

private theorem empty_goal (a : Model g) (zero : ¬ 0 < g.m) : a.batch = [] := by
  have eq : JoinAction.values a.left = [] := List.eq_nil_of_length_eq_zero
    (a.align.rows.symm.trans (by omega))
  simp [Model.batch,Uniform2752.JoinBatch.goal,Uniform2752.JoinPairs.payloads,
    Uniform2752.JoinPairs.order,eq,Uniform2752.JoinReuse.rows]

private theorem empty_count (a : Model g) : g.r = (cells a.prior []).length := by
  simp [cells,a.align.prior]

theorem ordered_start (cfg : Config a q) (site : Site b r) (pc : s.pc = loc b (r+60)) (h : HT3.Loop.Input g p m s)
    (data : Inputs a s) (wire : Wire cfg s) (prior : Stored s g.a m a.value a.prior) :
    ∃ u,
      Steps Signer.image s (setup g) (setup g) u ∧ RegsPreserved TopCombine.scratch s u ∧
      u.mem = (completed s g.f).mem ∧ Walk cfg b r p m g.r (comparisons g) u [] := by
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

    have pos : JoinAction.Position a 0 0 [] [] :=
      ⟨Uniform2752.JoinBatch.start _ _ _ _ _ (by rw [← a.align.rows];exact live),rfl⟩
    rw [setup,if_pos live]
    exact ⟨v,st.trans init,both,same,JoinLive.walk cfg site h.toBounds
      (next.trans at_compare) state (JoinLive.State.setup wire h.toBounds prior data.old same)
      (initialized data cfg.left cfg.right same) pos (empty_count a) turns0.le⟩
  · have jump := TopCombine.end_left_shared c here (by rw [test,decide_eq_false live])
    let v := u.setPC (TopCombine.addrAt true (loc b r) 351)
    have buf : Ready g v [] := ready.move (fun _ _ => rfl) rfl
    have regs : RegsPreserved TopCombine.scratch s v := reg
    rw [setup,if_neg live]
    refine ⟨v,st.trans jump,regs,mem,JoinLive.finish site (s := v) at_filter buf
      (h.fields regs mem) h.toBounds ?_ (comparisons g) ?_ ?_⟩
    · rw [empty_goal a live]
      exact JoinLive.State.setup wire h.toBounds prior data.old mem
    · rw [empty_goal a live];rfl
    · rw [empty_goal a live,empty_count a]

theorem ordered_full (cfg : Config a q) (site : Site b r) (pc : s.pc = loc b (r+60)) (h : HT3.Loop.Input g p m s)
    (data : Inputs a s) (wire : Wire cfg s) (prior : Stored s g.a m a.value a.prior) :
    ∃ t ys blocks cycles, Run q s t blocks cycles ∧
      Batch q b r g p m s t ys blocks cycles ∧
      Points g.a a.prior a.batch ys ∧ g.r+blocks = (cells a.prior a.batch).length ∧
      JoinPick.Linked t g.a m a.left a.right a.value (cells a.prior a.batch) := by
  obtain ⟨u,prep,regs,mem,t,ys,blocks,cycles,tr,points,size,stored⟩ := ordered_start cfg site pc h data wire prior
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
    Nat.add_le_add_left out.bound _,u,cycles,prep,tr,rfl⟩,points,size,stored⟩
  · exact (frame _ ⟨by omega,by omega⟩ (by omega) (by omega) (by omega) (by omega)).trans
      h.initial.data.complete
  · exact tr.order le_rfl

#print axioms ordered_full
end
end Alias29.U2752.OwnerLoop.Clean
