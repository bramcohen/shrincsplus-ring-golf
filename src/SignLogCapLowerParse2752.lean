import SignRouteTipReduce
import SignLogCode2752
import VerificationFixedHash

/-! Capped placements of SignRouteTipExtra and SignRouteTipReduce.
See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.Meter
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

#print axioms parse
#print axioms second_call
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.Meter
