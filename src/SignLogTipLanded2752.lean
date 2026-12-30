import SignLogTipReply2752

/-! See docs/reduction/SignLogTipReply2752.md. -/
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

variable {s t u v z : MachineState} {l : Layer} {a : BitVec 256} {h : Hash} {im : Image}

private theorem tag_read (f : LogHeap.First l s t) : (LowerFrames.Packet.request l t).getReg .x9 = LowerFrames.Packet.tag l s := by
  have word : (LowerFrames.Packet.request l t).getMem 0x2000 = LowerFrames.Packet.tag l s :=
    LogHeap.Packet.input f 0 (by decide)
  rw [← word]
  simp only [LowerFrames.Packet.request,LowerFrames.Packet.prepare,LowerFrames.Packet.block.res,Result.toState_getMem,
    memEval_cons,memEval_nil,Addr.eval,E.eval,f.packet]
  rfl

private theorem nonce (f : LogHeap.First l s t) : (LowerFrames.Packet.request l t).getReg .x17 = 0 := by
  have al : (t.getReg .x4).toNat % 8 = 0 := by rw [f.frame]; cases l <;> decide
  have e : TopSeek.word t (t.getReg .x4) 4 = TopSeek.word t (t.getReg .x4) 0 := by
    rw [TopSeek.word_eq_getWord32 al,TopSeek.word_eq_getWord32 al]
    exact congrArg (BitVec.zeroExtend 64) f.empty
  simp only [TopSeek.word,show alignToDword (w 4) = 0#64 from rfl,
    show alignToDword (w 0) = 0#64 from rfl,BitVec.add_zero] at e
  change (extractWord32 (t.getMem (t.getReg .x4)) 1).zeroExtend 64 =
    (extractWord32 (t.getMem (t.getReg .x4)) 0).zeroExtend 64 at e
  change ((extractWord32 (t.getMem (t.getReg .x4)) 1).zeroExtend 64 -
    (extractWord32 (t.getMem (t.getReg .x4)) 0).zeroExtend 64) >>> (5 : Nat) = 0
  rw [e,BitVec.sub_self]
  rfl

private theorem first_reply (f : LogHeap.First l s t) (a : BitVec 256) :
    Tip.Answer (writeHash (LowerFrames.Packet.request l t) a) a ∧
    (writeHash (LowerFrames.Packet.request l t) a).getMem 0x2008 = s.getMem 0xb2008 := by
  have dst : (LowerFrames.Packet.request l t).getReg .x12 = 0x2040 := f.output
  refine ⟨⟨f.mode,f.packet,f.size,f.output,f.radix,?_⟩,?_⟩
  · intro j hj
    rw [writeHash,dst]
    interval_cases j <;> rfl
  · rw [writeHash,dst]
    change (LowerFrames.Packet.request l t).getMem 0x2008 = _
    exact LogHeap.Packet.input f 1 (by decide)


theorem land (h : Hash) (f : LogHeap.First l u v) :
    let z := replied l h u v
    let a := h (LowerFrames.Packet.query l u)
    ∃ t, Prefix image h (stop l) z t (Tip.replySteps l) ∧
      TracePrefix h (stop l) z t (Tip.replySteps l) (extraCalls l z a) ∧
      Tip.Landed h l u v t := by
  dsimp only
  let a := h (LowerFrames.Packet.query l u)
  let q := LowerFrames.Packet.request l v
  let z := writeHash q a
  have pc : z.pc = tipPC l + 124 := by
    change tipPC l + 120 + 4 = _
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨ans,index⟩ := first_reply f a
  obtain ⟨t,run,trace,parsed,frame⟩ := tip_reply h pc ans
  have tag : z.getReg .x9 = LowerFrames.Packet.tag l u := tag_read f
  have out : Tip.Parsed l t (Tip.firstAnswer l h u) := by
    unfold Tip.firstAnswer
    rw [tag,index] at parsed
    exact parsed
  have reg (x : Reg) (hx : x ∉ Tip.clobber) (hy : x ∉ LowerFrames.Packet.scratch) :
      t.getReg x = v.getReg x := (frame.keep x hx).trans (LowerFrames.Packet.kept l v x hy)
  refine ⟨t,run,trace,out,(frame.keep .x17 (by decide)).trans (nonce f),
    (reg _ (by decide) (by decide)).trans f.frame,
    (reg _ (by decide) (by decide)).trans f.control,
    (reg _ (by decide) (by decide)).trans f.root,
    (reg _ (by decide) (by decide)).trans f.batch,
    (reg _ (by decide) (by decide)).trans f.saved,
    (reg _ (by decide) (by decide)).trans f.last,frame.index.trans index,
    reg _ (by decide) (by decide),?_⟩
  intro x hx
  exact (frame.mem _ hx).trans (LogHeap.Packet.reply_frame f a x hx)

end Alias29.U2752.SignerLog.Scan.PathWindow
