import VerificationFixedHash
import SignLogWalk2752
import SignLogFirstPacket2752
import SignRouteTipSaved

/-! See docs/reduction/SignLogTipReply2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open LowerFrames (tipPC seekPC)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

def parser (l : Layer) : Walk.Blocks :=
  [(Tip.finalPC l,Tip.tailCode l),(Tip.reducePC l,Tip.reduceCode)]

def extra (l : Layer) : Walk.Blocks := [(tipPC l + 124,Tip.secondCode)]

variable {s t u : MachineState} {l : Layer} {a : BitVec 256} {im : Image}

theorem parser_old (l : Layer) : Walk.Placed Signer.image (parser l) := by
  cases l <;> refine ⟨?_,?_,trivial⟩ <;>
    exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem parser_new (l : Layer) : Walk.Placed image (parser l) := by
  cases l <;> refine ⟨?_,?_,trivial⟩ <;>
    exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem extra_old (more : l ≠ .ht0) :
    CodeAt Signer.image (tipPC l + 124) Tip.secondCode := by
  cases l
  · exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  · exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  · exact (more rfl).elim

theorem extra_new (more : l ≠ .ht0) :
    CodeAt image (tipPC l + 124) Tip.secondCode := by
  cases l
  · exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  · exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  · exact (more rfl).elim

theorem parse_run (dst : Walk.Placed im (parser l))
    (pc : s.pc = Tip.finalPC l) (ans : Tip.Answer s a) :
    ∃ t, Steps im s 13 16 t ∧ Quiet im (stop l) s t 13 ∧ Tip.Parsed l t a ∧ Tip.Frame s t := by
  obtain ⟨t,run,out,fr⟩ := Tip.parse pc ans
  have ok : Walk.test (parser l) 13 s.pc := by rw [pc]; cases l <;> decide +kernel
  obtain ⟨steps,q⟩ := Walk.transfer l (parser_old l) dst ok run le_rfl
  exact ⟨t,steps,q,out,fr⟩

theorem extra_paid (more : l ≠ .ht0) (dst : CodeAt im (tipPC l + 124) Tip.secondCode)
    (pc : s.pc = tipPC l + 124) (ans : Tip.Answer s a) :
    Steps im s 15 15 (Tip.packet l s) ∧ Quiet im (stop l) s (Tip.packet l s) 15 ∧
    Issued.QueryAt im (Tip.query (s.getReg .x9) (s.getMem 0x2008) a) (Tip.packet l s) := by
  obtain ⟨run,op⟩ := Tip.second more pc ans
  have ok : Walk.test (extra l) 15 s.pc := by rw [pc]; cases l <;> decide +kernel
  obtain ⟨steps,q⟩ := (Walk.transfer l (im := im) (old := Signer.image) (bs := extra l) ⟨extra_old more,trivial⟩
    ⟨dst,trivial⟩ ok run le_rfl)
  have atHash : (Tip.packet l s).pc = tipPC l + 124 + BitVec.ofNat 64 (4*15) := by
    change tipPC l + 184 = _
    rw [BitVec.add_assoc]
    rfl
  exact ⟨steps,q,(CodeAt.fetch_at dst 15 _ rfl _ atHash).trans rfl,op.mode,op.valid,op.input⟩

#print axioms extra_paid

theorem extra_run (more : l ≠ .ht0) (dst : CodeAt im (tipPC l + 124) Tip.secondCode)
    (pc : s.pc = tipPC l + 124) (ans : Tip.Answer s a) :
    Quiet im (stop l) s (Tip.packet l s) 15 ∧
    Issued.QueryAt im (Tip.query (s.getReg .x9) (s.getMem 0x2008) a) (Tip.packet l s) := by
  exact (extra_paid more dst pc ans).2

#print axioms extra_run

def extraCalls (l : Layer) (s : MachineState) (a : BitVec 256) : List Query :=
  match l with
  | .ht0 => []
  | _ => [Tip.query (s.getReg .x9) (s.getMem 0x2008) a]

theorem tip_reply_paid (h : Hash) (pc : s.pc = tipPC l + 124) (ans : Tip.Answer s a) :
    ∃ t, Prefix image h (stop l) s t (Tip.replySteps l) ∧
      TracePrefix h (stop l) s t (Tip.replySteps l) (extraCalls l s a) ∧
      FixedSegment image h (Eq t) s ((extraCalls l s a).map (fun q => q.blocks)).sum 31 ∧
      Tip.Parsed l t (Tip.reply l h (s.getReg .x9) (s.getMem 0x2008) a) ∧ Tip.Frame s t := by
  rcases Classical.em (l = .ht0) with rfl|more
  · obtain ⟨t,run,q,out,fr⟩ := parse_run (parser_new .ht0) pc ans
    refine ⟨t,(q.sound h).1,(q.sound h).2,?_,out,fr⟩
    exact (FixedSegment.steps run (FixedSegment.next (h := h) (post := Eq t) rfl)).weaken
      (Nat.zero_le _) (by decide)
  obtain ⟨prep,q,op⟩ := extra_paid more (extra_new more) pc ans
  let b := h (Tip.query (s.getReg .x9) (s.getMem 0x2008) a)
  obtain ⟨answer,fr⟩ := Tip.second_reply l ans b
  have go : ¬ stop l (Tip.packet l s) := by
    have here : (Tip.packet l s).pc = tipPC l + 184 := rfl
    unfold stop
    rw [here]
    cases l <;> decide
  have ask := Prefix.hash (h := h) go op.op op.mode op.valid
  have call := TracePrefix.hash (h := h) go op.op op.mode op.valid
  rw [op.input] at ask call
  have pos : (writeHash (Tip.packet l s) b).pc = Tip.finalPC l := by
    cases l <;> first | rfl | exact (more rfl).elim
  obtain ⟨t,run,d,out,last⟩ := parse_run (parser_new l) pos answer
  have steps := (q.sound h).1.trans (ask.trans (d.sound h).1)
  have trace := (q.sound h).2.trans (call.trans (d.sound h).2)
  have e : Tip.replySteps l = 15 + (1 + 13) := by
    cases l <;> first | rfl | exact (more rfl).elim
  have c : extraCalls l s a = [] ++ ([Tip.query (s.getReg .x9) (s.getMem 0x2008) a] ++ []) := by
    cases l <;> first | rfl | exact (more rfl).elim
  refine ⟨t,?_,?_,?_,?_,fr.trans last⟩
  · rw [e]; exact steps
  · rw [e,c]; exact trace
  · rw [c,← op.input]
    refine FixedSegment.steps (o := 16) prep (FixedSegment.hash (b := 0) op.op op.mode op.valid ?_)
    rw [op.input]
    exact .steps run (.next rfl)
  · cases l <;> first | exact out | exact (more rfl).elim

#print axioms tip_reply_paid

theorem tip_reply (h : Hash) (pc : s.pc = tipPC l + 124) (ans : Tip.Answer s a) :
    ∃ t, Prefix image h (stop l) s t (Tip.replySteps l) ∧
      TracePrefix h (stop l) s t (Tip.replySteps l) (extraCalls l s a) ∧
      Tip.Parsed l t (Tip.reply l h (s.getReg .x9) (s.getMem 0x2008) a) ∧ Tip.Frame s t := by
  obtain ⟨t,p,q,_,r⟩ := tip_reply_paid h pc ans
  exact ⟨t,p,q,r⟩

#print axioms tip_reply

end Alias29.U2752.SignerLog.Scan.PathWindow
