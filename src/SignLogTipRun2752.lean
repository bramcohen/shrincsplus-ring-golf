import SignLogTipStoreRun2752
import SignLogTipReply2752
import SignRouteTipDraw

/-!
One whole tip on the installed image at a frame holding `n` records (cost plan H3, machine side):
the packet and HASH call, the reply and reduction (`Tip.Draw`, both calls at HT1 and HT2), the
store, the twin scan and the END update.

* `tip_draw`: the draw words placed in both images, then `tip_reply`; it is
  `SignLogTipDraw2752.draw` without that module's imports (that module is not built).
* `Ready l n s`: the tip word with `TopHash.TipReady`, mode zero, the store space of the frame,
  START aligned and above the frame, `n` records below END, a parent that is not the root and the
  frame at or above 0x2060.
* `tip_run`: from the tip word, at most `drawSteps l + 7n + 30` steps, the calls `drawCalls l h s`,
  to the resume word `TopSeek.loc (seekPC l) 18`. The exit is `TipStore.TipStored` and `TipTwin`
  against the reduced state `t`, with `TopHash.Frame s t` and `t.x17 = TopHash.nonce s`.

Hypotheses: the fields of `Ready`. Jointly satisfiable: the first tip of `first_save` (`n = 0`).
-/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open LowerFrames (tipPC seekPC cut addr w)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open TopHash (tipState tipWords tipHeader TipReady start slot)
open TopSeek (loc)
variable {l : Layer} {s t : MachineState} {n : Nat} {h : Hash}

def tipCode (l : Layer) : Walk.Blocks := [(tipPC l,TopHash.code.take 31)]

theorem tip_old (l : Layer) : Walk.Placed Signer.image (tipCode l) := by
  cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩

theorem tip_new (l : Layer) : CodeAt image (tipPC l) (TopHash.code.take 31) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

def tipCalls (l : Layer) (h : Hash) (s : MachineState) : List Query :=
  let q := TopHash.packet (tipWords s)
  q :: extraCalls l (writeHash (tipState s (tipPC l)) (h q)) (h q)

theorem tip_draw_paid (h : Hash) (pc : s.pc = tipPC l) (e : TipReady s) :
    ∃ t, Prefix image h (stop l) s t (Tip.drawSteps l) ∧
      TracePrefix h (stop l) s t (Tip.drawSteps l) (tipCalls l h s) ∧
      FixedSegment image h (Eq t) s ((tipCalls l h s).map (fun q => q.blocks)).sum 61 ∧
      Tip.Draw.Reduced h l s t ∧ LowerFrame s t := by
  have call := Tip.Draw.issue pc e
  have ok : Walk.test (tipCode l) 30 s.pc := by rw [pc]; cases l <;> decide +kernel
  obtain ⟨run,quiet⟩ := (Walk.transfer l (im := image) (tip_old l) ⟨tip_new l,trivial⟩
    ok call.prep le_rfl)
  have prep := quiet.sound h
  have go : ¬ stop l (tipState s (tipPC l)) := by
    have here : (tipState s (tipPC l)).pc = tipPC l + 120 := rfl
    unfold stop
    rw [here]
    cases l <;> decide
  have op : fetch image (tipState s (tipPC l)) = some (.base .ECALL) :=
    (CodeAt.fetch_at (tip_new l) 30 0x73 rfl _ rfl).trans rfl
  have ask := Prefix.hash (h := h) go op call.ports.mode call.valid
  have trace := TracePrefix.hash (h := h) go op call.ports.mode call.valid
  rw [call.input] at ask trace
  let a := h (TopHash.packet (tipWords s))
  let z := writeHash (tipState s (tipPC l)) a
  obtain ⟨ans,frame⟩ := call.answer a
  have pos : z.pc = tipPC l + 124 := by
    change tipPC l + 120 + 4 = _
    rw [BitVec.add_assoc]
    rfl
  have ready : Tip.Answer z a := ⟨ans.mode,ans.src,ans.bytes,ans.dst,ans.radix,ans.words⟩
  obtain ⟨t,path,qs,paid,out,after⟩ := tip_reply_paid h pos ready
  have index : z.getMem 0x2008 = s.getMem 0x2008 := frame.tree
  have tag : z.getReg .x9 = tipHeader s := rfl
  rw [index,tag] at out
  have full : TopHash.Frame s t := by
    apply frame.trans
    refine ⟨?_,after.mem,after.index⟩
    intro x hx
    exact after.keep x (by simp only [TopHash.clobber,Tip.clobber,List.mem_cons,
      List.not_mem_nil] at hx ⊢; tauto)
  refine ⟨t,prep.1.trans (ask.trans path),prep.2.trans (trace.trans qs),?_,
    ⟨out,(after.keep .x17 (by decide)).trans rfl,full⟩,
    LowerFrame.of_full fun x hx => full.mem x (away_packet hx)⟩
  simp only [tipCalls,List.map_cons,List.sum_cons]
  rw [← call.input]
  refine FixedSegment.steps (o := 31) run (FixedSegment.hash op call.ports.mode call.valid ?_)
  rw [call.input]
  exact paid

#print axioms tip_draw_paid

theorem tip_draw (h : Hash) (pc : s.pc = tipPC l) (e : TipReady s) :
    ∃ t, Prefix image h (stop l) s t (Tip.drawSteps l) ∧
      TracePrefix h (stop l) s t (Tip.drawSteps l) (tipCalls l h s) ∧
      Tip.Draw.Reduced h l s t ∧ LowerFrame s t := by
  obtain ⟨t,p,q,_,r⟩ := tip_draw_paid h pc e
  exact ⟨t,p,q,r⟩

#print axioms tip_draw

/-- The tip word of a frame holding `n` records. -/
structure Ready (l : Layer) (n : Nat) (s : MachineState) : Prop where
  pc : s.pc = tipPC l
  tip : TipReady s
  batch : s.getReg .x7 = 0
  space : TopHash.Space s
  before : (s.getReg .x4).toNat + 64 ≤ (TopHash.start s).toNat
  aligned : (TopHash.start s).toNat % 8 = 0
  count : (TopHash.start s).toNat + 32*n = (slot s).toNat
  deep : TopHash.parent s ≠ s.getReg .x6
  low : 0x2060 ≤ (s.getReg .x4).toNat

/-- The reduced state keeps every frame field the store reads. -/
theorem Ready.pending (r : Ready l n s) (d : Tip.Draw.Reduced h l s t) :
    TipStore.Pending l (Tip.Draw.answer l h s) n t ∧ 0x2060 ≤ (t.getReg .x4).toNat ∧
      TopHash.start t = TopHash.start s ∧ slot t = slot s := by
  have f := d.frame
  have e4 : t.getReg .x4 = s.getReg .x4 := f.regs .x4 (by decide)
  have e6 : t.getReg .x6 = s.getReg .x6 := f.regs .x6 (by decide)
  have e7 : t.getReg .x7 = s.getReg .x7 := f.regs .x7 (by decide)
  obtain ⟨space,sl,_⟩ := r.space.move f
  have hi := r.space.nodeFrame.hi
  have small : MEMORY_BYTES < 2^64 := by decide
  have low := r.low
  have m0 : t.getMem (s.getReg .x4) = s.getMem (s.getReg .x4) := f.mem _ (.inr low)
  have st : TopHash.start t = TopHash.start s := by unfold TopHash.start; rw [e4,m0]
  have m16 : t.getMem (s.getReg .x4 + 16) = s.getMem (s.getReg .x4 + 16) :=
    f.mem _ (.inr (by rw [BitVec.toNat_add_of_lt (by change _ + 16 < _; omega)]; change _ ≤ _ + 16; omega))
  have par : TopHash.parent t = TopHash.parent s := by unfold TopHash.parent; rw [e4,m16]
  refine ⟨⟨d.parsed,e7.trans r.batch,space,?_,?_,?_,?_⟩,e4 ▸ low,st,sl⟩
  · rw [e4,st]; exact r.before
  · rw [st]; exact r.aligned
  · rw [st,sl]; exact r.count
  · rw [par,e6]; exact r.deep

/-- One tip, from the tip word to the resume word. -/
theorem tip_run_paid (h : Hash) (r : Ready l n s) :
    ∃ t z k tw, Prefix image h (stop l) s z k ∧ TracePrefix h (stop l) s z k (tipCalls l h s) ∧
      FixedSegment image h (Eq z) s ((tipCalls l h s).map (fun q => q.blocks)).sum (7*n+106) ∧
      k ≤ Tip.drawSteps l + (7*n+30) ∧ z.pc = loc (seekPC l) 18 ∧
      Tip.Draw.Reduced h l s t ∧ TopHash.start t = TopHash.start s ∧ slot t = slot s ∧
      TipStore.TipStored l t z (Tip.Draw.answer l h s) n tw ∧
      TipStore.TipTwin l t (Tip.Draw.answer l h s) n tw := by
  obtain ⟨t,p1,q1,draw,d,_⟩ := tip_draw_paid h r.pc r.tip
  obtain ⟨p,low,st,sl⟩ := r.pending d
  obtain ⟨z,k,tw,p2,q2,bound,store,pc,stored,twin⟩ := TipStore.tip_stored_paid h p low
  have calls : tipCalls l h s ++ [] = tipCalls l h s := List.append_nil _
  have q := q1.trans q2
  rw [calls] at q
  refine ⟨t,z,_,tw,p1.trans p2,q,?_,by omega,pc,d,st,sl,stored,twin⟩
  exact (draw.bind (final := Eq z) (b' := 0) (o' := 7*n+45) (fun _ e => e ▸ store)).weaken
    (by omega) (by omega)

#print axioms tip_run_paid

theorem tip_run (h : Hash) (r : Ready l n s) :
    ∃ t z k tw, Prefix image h (stop l) s z k ∧ TracePrefix h (stop l) s z k (tipCalls l h s) ∧
      k ≤ Tip.drawSteps l + (7*n+30) ∧ z.pc = loc (seekPC l) 18 ∧
      Tip.Draw.Reduced h l s t ∧ TopHash.start t = TopHash.start s ∧ slot t = slot s ∧
      TipStore.TipStored l t z (Tip.Draw.answer l h s) n tw ∧
      TipStore.TipTwin l t (Tip.Draw.answer l h s) n tw := by
  obtain ⟨t,z,k,tw,p,q,_,rest⟩ := tip_run_paid h r
  exact ⟨t,z,k,tw,p,q,rest⟩

#print axioms Ready.pending
#print axioms tip_run
end Alias29.U2752.SignerLog.Scan.PathWindow
