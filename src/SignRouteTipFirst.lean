import SignRouteTipReduce
import SignRouteTree

/-! The first left descent reaches the first three leaf records.
The first nonce is zero. The observed reply is already reduced at
the entry to the list insertion block. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open LowerFrames (tipPC choose w seekPC First)
open Issued (QueryAt)
open RingRows (Run)
open LowerLeaf (Exact)
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 2100000

variable {l : Layer} {s t u : MachineState} {a : BitVec 256} {h : Hash}
open LowerFrames (cut addr)

def firstAnswer (l : Layer) (h : Hash) (u : MachineState) :=
  reply l h (LowerFrames.Packet.tag l u) (u.getMem 0xb2008) (h (LowerFrames.Packet.query l u))

private theorem tag_read (f : First l s t) : (LowerFrames.Packet.request l t).getReg .x9 = LowerFrames.Packet.tag l s := by
  have word : (LowerFrames.Packet.request l t).getMem 0x2000 = LowerFrames.Packet.tag l s :=
    LowerFrames.Packet.input f 0 (by decide)
  rw [← word]
  simp only [LowerFrames.Packet.request,LowerFrames.Packet.prepare,LowerFrames.Packet.block.res,Result.toState_getMem,
    memEval_cons,memEval_nil,Addr.eval,E.eval,f.packet]
  rfl

private theorem nonce (f : First l s t) : (LowerFrames.Packet.request l t).getReg .x17 = 0 := by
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

private theorem first_reply (f : First l s t) (a : BitVec 256) :
    Answer (writeHash (LowerFrames.Packet.request l t) a) a ∧
    (writeHash (LowerFrames.Packet.request l t) a).getMem 0x2008 = s.getMem 0xb2008 := by
  have dst : (LowerFrames.Packet.request l t).getReg .x12 = 0x2040 := f.output
  refine ⟨⟨f.mode,f.packet,f.size,f.output,f.radix,?_⟩,?_⟩
  · intro j hj
    rw [writeHash,dst]
    interval_cases j <;> rfl
  · rw [writeHash,dst]
    change (LowerFrames.Packet.request l t).getMem 0x2008 = _
    exact LowerFrames.Packet.input f 1 (by decide)

structure Landed (h : Hash) (l : Layer) (u s t : MachineState) : Prop where
  parsed : Parsed l t (firstAnswer l h u)
  nonce : t.getReg .x17 = 0
  node : t.getReg .x4 = addr (cut l)
  ctrl : t.getReg .x3 = 0xb2000
  root : t.getReg .x6 = 0x92040
  batch : t.getReg .x7 = 0
  twins : t.getReg .x26 = 0
  last : t.getReg .x28 = addr (LowerFrames.length l)
  index : t.getMem 0x2008 = u.getMem 0xb2008
  state : t.getReg .x2 = s.getReg .x2
  mem : ∀ x, Away x → t.getMem x = s.getMem x

theorem Landed.transfer (out : Landed h l u s t) : Transfer s t := by
  refine ⟨out.state,out.mem _ (by unfold Away; decide),out.mem _ (by unfold Away; decide),?_⟩
  intro x safe
  apply out.mem
  unfold Safe at safe
  unfold Away
  omega

theorem descend_exact {r : MachineState} (h : Hash) (init : Initial l r u s) :
    ∃ t, Exact h s t (18*LowerFrames.joins l + 6 + drawSteps l)
      (18*LowerFrames.joins l + 6 + drawCycles l) (blocks l) ∧ Landed h l u s t := by
  obtain ⟨v,walk,atTip,ptr,keep⟩ := LowerFrames.to_tip init.ready init.pc init.node
  have f := LowerFrames.first (init.ready.keep keep) atTip ptr
  let a := h (LowerFrames.Packet.query l u)
  let q := LowerFrames.Packet.request l v
  let z := writeHash q a
  have op := LowerFrames.Packet.at_hash f
  have issue : Exact h q z 1 130 1 := by
    unfold z a q
    rw [← op.input]
    exact .hash op.op op.mode op.valid (by rw [op.input]; rfl)
  have pc : z.pc = tipPC l + 124 := by
    change tipPC l + 120 + 4 = _
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨ans,index⟩ := first_reply f a
  obtain ⟨t,run,parsed,frame⟩ := finish_exact h pc ans
  have tag : z.getReg .x9 = LowerFrames.Packet.tag l u := tag_read f
  have out : Parsed l t (firstAnswer l h u) := by
    unfold firstAnswer
    rw [tag,index] at parsed
    exact parsed
  have reg (x : Reg) (hx : x ∉ clobber) (hy : x ∉ LowerFrames.Packet.scratch) :
      t.getReg x = v.getReg x := (frame.keep x hx).trans (LowerFrames.Packet.kept l v x hy)
  refine ⟨t,?_,out,(frame.keep .x17 (by decide)).trans (nonce f),
    (reg _ (by decide) (by decide)).trans f.frame,
    (reg _ (by decide) (by decide)).trans f.control,
    (reg _ (by decide) (by decide)).trans f.root,
    (reg _ (by decide) (by decide)).trans f.batch,
    (reg _ (by decide) (by decide)).trans f.saved,
    (reg _ (by decide) (by decide)).trans f.last,frame.index.trans index,
    (reg _ (by decide) (by decide)).trans (keep.regs _ (by decide)),?_⟩
  · have draw := (Exact.steps (LowerFrames.Packet.run f)).trans (issue.trans run)
    exact ((Exact.steps walk).trans draw).price_eq rfl rfl (by cases l <;> rfl)
  · intro x hx
    exact (frame.mem _ hx).trans ((LowerFrames.Packet.reply_frame f a x hx).trans (congrFun keep.mem x))

theorem descend {r : MachineState} (h : Hash) (init : Initial l r u s) :
    ∃ t, Run h s t (blocks l) ∧ Landed h l u s t := by
  obtain ⟨t,path,out⟩ := descend_exact h init
  exact ⟨t,path.ring,out⟩

#print axioms Landed.transfer
#print axioms descend_exact
#print axioms descend
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
