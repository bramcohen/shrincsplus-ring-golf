import SignRouteTipReduce
import SignLogCode2752
import VerificationFixedHash
import SignRouteTipDraw

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.Meter
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (tipPC w)
open Issued (QueryAt)
variable {l : Layer} {s t u : MachineState} {a : BitVec 256} {h : Hash}

private theorem tail_at (l : Layer) : CodeAt SignerLog.image (finalPC l) (tailCode l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem reduce_at (l : Layer) : CodeAt SignerLog.image (reducePC l) reduceCode := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem tail_exec (l : Layer) :
    symRun {} (tailCode l) (finalPC l) 3 = some (tail l) := by
  cases l <;> rfl

private theorem tail_run (pc : s.pc = finalPC l) (ans : Answer s a) :
    ∃ t, Steps SignerLog.image s 3 3 t ∧ t.pc = reducePC l ∧ Answer t a ∧ Frame s t ∧
      t.getReg .x18 = 0 ∧ t.getReg .x19 = w (bits l) := by
  have ok : (tail l).obligs s := by cases l <;> trivial
  have step : Steps SignerLog.image s 3 3 ((tail l).toState s) := by
    have run := symRun_sound (tail_exec l) (tail_at l) s pc ok
    cases l <;> exact run
  refine ⟨_,step,rfl,?_,⟨SymState.regsPreserved (st := (tail l).st) (by cases l <;> rfl) s _,
    ?_,?_⟩,?_,?_⟩
  · cases l <;> exact ⟨ans.mode,ans.src,ans.len,ans.dst,ans.radix,ans.words⟩
  · intro x _
    cases l <;> rfl
  all_goals cases l <;> rfl

theorem parse (pc : s.pc = finalPC l) (ans : Answer s a) :
    ∃ t, Steps SignerLog.image s 13 16 t ∧ Parsed l t a ∧ Frame s t := by
  obtain ⟨u,st,here,r,f,z,amount⟩ := tail_run pc ans
  have ok : reduce.res.obligs u := by
    simp only [Result.obligs,reduce.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.dst]
    decide
  have step := symRun_reloc reduce rfl (reduce_at l) u here ok
  have eq : reduce.res.pc.eval u + (reducePC l - 0x1000#64) = reducePC l + 40 := by
    cases l <;> rfl
  rw [eq] at step
  have w0 : u.getMem (u.getReg .x12) = a.extractLsb' 0 64 := by
    rw [r.dst]; exact r.words 0 (by decide)
  have w1 : u.getMem (u.getReg .x12 + 8#64) = a.extractLsb' 64 64 := by
    rw [r.dst]; exact r.words 1 (by decide)
  have w2 : u.getMem (u.getReg .x12 + 16#64) = a.extractLsb' 128 64 := by
    rw [r.dst]; exact r.words 2 (by decide)
  have shift : (64#64 - u.getReg .x19).toNat % 64 = 64 - bits l := by
    rw [amount]; cases l <;> rfl
  have off : (u.getReg .x19).toNat % 64 = bits l := by
    rw [amount]; cases l <;> rfl
  refine ⟨endState l u,st.trans step,⟨⟨r.mode,r.src,r.len,r.dst,r.radix,r.words⟩,
    rfl,w0,?_,?_,z,amount⟩, f.trans ⟨SymState.regsPreserved (st:=reduce.res.st) rfl u _,
      fun _ _ => rfl,rfl⟩⟩
  · simp only [endState,SymState.toState_getReg,reduce.res,RegFile.get,E.eval,BinOp.eval,w1,shift]
    rfl
  · simp only [endState,SymState.toState_getReg,reduce.res,RegFile.get,E.eval,BinOp.eval,
      w1,w2,shift,r.radix,off]
    rfl

private theorem extra_at (more : l ≠ .ht0) :
    CodeAt SignerLog.image (tipPC l + 124) secondCode := by
  cases l <;> first | exact (more rfl).elim | exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem second_call (more : l ≠ .ht0) (pc : s.pc = tipPC l + 124) (ans : Answer s a) :
    Steps SignerLog.image s 15 15 (packet l s) ∧
    QueryAt SignerLog.image (query (s.getReg .x9) (s.getMem 0x2008) a) (packet l s) := by
  have exec : symRun {noAlias := true} secondCode (tipPC l + 124) 16 = some (pack l) := by
    cases l <;> rfl
  have ok : (pack l).obligs s := by
    simp only [Result.obligs,pack,extra.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ans.src,ans.dst]
    decide
  have op := (second more pc ans).2
  exact ⟨symRun_sound exec (extra_at more) s pc ok,
    symRun_ecall exec (extra_at more) s ok rfl,op.mode,op.valid,op.input⟩
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (tipPC choose)
variable {l : Layer} {s : MachineState} {a : BitVec 256}

def tailCost (l : Layer) : Nat := choose l 16 31 31

theorem reply_run (h : Hash) (pc : s.pc = tipPC l + 124) (ans : Answer s a) :
    ∃ t, FixedSegment SignerLog.image h (fun u => u = t) s (blocks l - 1) (tailCost l) ∧
      Parsed l t (reply l h (s.getReg .x9) (s.getMem 0x2008) a) ∧ Frame s t := by
  rcases Classical.em (l = .ht0) with rfl|more
  · obtain ⟨t,steps,out,frame⟩ := Meter.parse (l:=.ht0) pc ans
    exact ⟨t,FixedSegment.steps steps (FixedSegment.next (post := fun u => u = t) (s := t) (h := h) rfl),out,frame⟩
  obtain ⟨steps,op⟩ := second_call more pc ans
  let b := h (query (s.getReg .x9) (s.getMem 0x2008) a)
  obtain ⟨answer,frame⟩ := second_reply l ans b
  have pos : (writeHash (packet l s) b).pc = finalPC l := by
    cases l <;> first | rfl | exact (more rfl).elim
  obtain ⟨t,done,out,w⟩ := Meter.parse pos answer
  have ask : FixedSegment SignerLog.image h (fun u => u = t) (packet l s) 1 16 := by
    have price : (hashInput (packet l s)).blocks + 0 = 1 := by rw [op.input]; rfl
    rw [← price]
    refine .hash op.op op.mode op.valid ?_
    rw [op.input]
    exact .steps done (FixedSegment.next (post := fun u => u = t) (s := t) (h := h) rfl)
  have run := FixedSegment.steps steps ask
  refine ⟨t,?_,?_,frame.trans w⟩
  · cases l <;> first | exact run | exact (more rfl).elim
  · cases l <;> first | exact out | exact (more rfl).elim
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (tipPC)
open TopHash (TipReady tipState tipWords tipHeader)
variable {l : Layer} {s t : MachineState} {h : Hash}

private theorem prefix_at (l : Layer) : CodeAt SignerLog.image (tipPC l) (TopHash.code.take 31) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl



theorem issue (pc : s.pc = tipPC l) (e : TipReady s) :
    TopHash.Call SignerLog.image s (tipState s (tipPC l)) 30 (tipWords s) := by
  have block := prefix_at l
  have run := symRun_reloc TopHash.tip rfl (CodeAt.sub block 0 30 (by decide)) s
    (pc.trans (BitVec.add_zero _).symm) e.valid
  rw [bv_reloc_off _ _ _ 120 (by simp [TopHash.tip.res,E.eval])] at run
  have old := Draw.issue pc e
  exact ⟨run,(CodeAt.fetch_at block 30 0x73 rfl _ rfl).trans decode_ecall,
    old.ports,old.input,old.frame⟩

theorem draw (h : Hash) (pc : s.pc = tipPC l) (e : TipReady s) :
    ∃ t, FixedSegment SignerLog.image h (fun u => u = t) s (blocks l) (30 + tailCost l) ∧
      Draw.Reduced h l s t := by
  have call := issue pc e
  let a := h (TopHash.packet (tipWords s))
  let z := writeHash (tipState s (tipPC l)) a
  obtain ⟨ans,frame⟩ := call.answer a
  have pos : z.pc = tipPC l + 124 := by
    change tipPC l + 120 + 4 = _
    rw [BitVec.add_assoc]
    rfl
  have ready : Answer z a := ⟨ans.mode,ans.src,ans.bytes,ans.dst,ans.radix,ans.words⟩
  obtain ⟨t,path,out,after⟩ := reply_run h pos ready
  have index : z.getMem 0x2008 = s.getMem 0x2008 := frame.tree
  have tag : z.getReg .x9 = tipHeader s := by rfl
  rw [index,tag] at out
  refine ⟨t,?_,out,(after.keep .x17 (by decide)).trans rfl,frame.trans ?_⟩
  · have ask : FixedSegment SignerLog.image h (fun u => u = t)
        (tipState s (tipPC l)) (1 + (blocks l - 1)) (tailCost l) := by
      have price : (hashInput (tipState s (tipPC l))).blocks = 1 := by rw [call.input]; rfl
      rw [← price]
      refine .hash call.op call.ports.mode call.valid ?_
      rw [call.input]
      exact path
    exact (FixedSegment.steps call.prep ask).weaken (by cases l <;> decide) le_rfl
  · refine ⟨?_,after.mem,after.index⟩
    intro x hx
    exact after.keep x (by simp only [TopHash.clobber,clobber,List.mem_cons,List.not_mem_nil] at hx ⊢; tauto)
end

end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.Meter
