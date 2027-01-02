import SignLogCapLowerPlaced2752
import SignLogCapLowerPending2752
import SignLogCapLowerHash2752

namespace Alias29.U2752.OwnerMatched.Meter
set_option maxRecDepth 26000
set_option maxHeartbeats 2500000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall.Tip (matched codeBase site)
open LowerFrames (seekPC)
open TopHash
open TopSeek (loc)
variable {l : Layer} {s : MachineState}

theorem pair_call (pc : s.pc = loc (seekPC l) (matched l)) (h : PairReady s) :
    Call SignerLog.image s (pairState s (codeBase l)) 13 (pairWords s) := by
  have here : s.pc = codeBase l + 136 := pc.trans at_entry.symm
  have block : CodeAt SignerLog.image (codeBase l + 136) ((OwnerMatched.code (matched l)).take 42) :=
    by unfold codeBase; rw [at_entry]; exact prefix_at l
  have branch : fetch SignerLog.image s = some (.base (.BEQ .x4 .x6 576)) :=
    (CodeAt.fetch_at block 0 _ rfl s (by rw [here]; exact (BitVec.add_zero _).symm)).trans rfl
  have step : ordinaryStep s (.base (.BEQ .x4 .x6 576)) = some (s.setPC (codeBase l+140)) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,here,
      BitVec.add_assoc,beq_false_of_ne h.nonroot,Bool.false_eq_true,if_false]
    rfl
  have prep : CodeAt SignerLog.image (codeBase l+140) ((TopHash.code.drop 35).take 12) := by
    have sub := CodeAt.sub block 1 12 (by rw [List.length_take,code_length]; decide)
    rw [BitVec.add_assoc] at sub
    exact sub
  have run := symRun_reloc TopHash.pair rfl prep (s.setPC (codeBase l+140))
    rfl ((Oblig.all_setPC s _ _).mpr h.valid)
  rw [bv_reloc_off _ _ _ 188 (by simp [TopHash.pair.res,E.eval]),SymState.toState_setPC_base] at run
  have old := h.call_shared (site l).pair here
  refine ⟨.step branch step run,?_,old.ports,old.input,old.frame⟩
  exact (CodeAt.fetch_at block 13 0x73 rfl _ (by
    change codeBase l + 188 = _
    rw [BitVec.add_assoc]; rfl)).trans decode_ecall

theorem pair_reply (pc : s.pc = loc (seekPC l) (matched l)) (h : PairReady s) (a : BitVec 256) :
    Steps SignerLog.image (writeHash (pairState s (codeBase l)) a) 11 14
      (pairResult s (codeBase l) a) ∧
    Parsed s (pairResult s (codeBase l) a) a (s.getReg .x17) (s.getReg .x18) := by
  have block : CodeAt SignerLog.image (codeBase l + 136) ((OwnerMatched.code (matched l)).take 42) :=
    by unfold codeBase; rw [at_entry]; exact prefix_at l
  have tail : CodeAt SignerLog.image (codeBase l + 192) ((TopHash.code.drop 48).take 1) := by
    have sub := CodeAt.sub block 14 1 (by rw [List.length_take,code_length]; decide)
    rw [BitVec.add_assoc] at sub
    exact sub
  have red : CodeAt SignerLog.image (codeBase l + 196) ((TopHash.code.drop 49).take 10) := by
    have sub := CodeAt.sub block 15 10 (by rw [List.length_take,code_length]; decide)
    rw [BitVec.add_assoc] at sub
    exact sub
  let t := writeHash (pairState s (codeBase l)) a
  let u := pairTail.res.st.toState t (codeBase l+196)
  have start : t.pc = codeBase l + 192 := by
    change codeBase l + 188 + 4 = _
    rw [BitVec.add_assoc]
    rfl
  have step := symRun_reloc pairTail rfl tail t start True.intro
  rw [bv_reloc_off _ _ _ 196 (by simp [pairTail.res, E.eval])] at step
  have dst : u.getReg .x12 = 0x2040 := h.dst
  have valid : TopHash.reduce.res.obligs u := by
    simp only [Result.obligs, TopHash.reduce.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, dst]
    decide
  have run := symRun_reloc TopHash.reduce rfl red u rfl valid
  rw [bv_reloc_off _ _ _ 236 (by simp [TopHash.reduce.res, E.eval])] at run
  exact ⟨step.trans run,(h.reply_shared (site l).pair (pc.trans at_entry.symm) a).2.2⟩
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall
open Tip (matched codeBase)
open LowerFrames (seekPC tipPC)
open TopHash
variable {l : Layer} {s : MachineState}

theorem pair_record (h : Hash) (pc : s.pc = TopSeek.loc (seekPC l) (matched l))
    (pair : PairReady s) (space : Space s) :
    ∃ v, FixedSegment SignerLog.image h (fun u => u = pending l v) s 1 59 ∧
      Parsed s v (h (packet (pairWords s))) (s.getReg .x17) (s.getReg .x18) ∧ Space v := by
  have call := pair_call pc pair
  obtain ⟨reply,out⟩ := pair_reply pc pair (h (packet (pairWords s)))
  obtain ⟨valid,_,_⟩ := space.move out.toFrame
  have save := write (l := l) (s := pairResult s (codeBase l) (h (packet (pairWords s)))) rfl valid
  let v := pairResult s (codeBase l) (h (packet (pairWords s)))
  have ask : FixedSegment SignerLog.image h (fun u => u = pending l v)
      (pairState s (codeBase l)) 1 46 := by
    have price : (hashInput (pairState s (codeBase l))).blocks + 0 = 1 := by rw [call.input]; rfl
    rw [← price]
    refine .hash call.op call.ports.mode call.valid ?_
    rw [call.input]
    exact .steps (reply.trans save) (FixedSegment.next
      (post := fun u => u = pending l v) (s := pending l v) rfl)
  exact ⟨v,.steps call.prep ask,out,valid⟩

theorem leaf_record (h : Hash) (pc : s.pc = tipPC l) (ready : TipReady s) (space : Space s) :
    ∃ v, FixedSegment SignerLog.image h (fun u => u = pending l v) s
      (Tip.blocks l) (30 + Tip.Meter.tailCost l + 32) ∧
      Tip.Draw.Reduced h l s v ∧ Space v := by
  obtain ⟨v,path,out⟩ := Tip.Meter.draw h pc ready
  obtain ⟨valid,_,_⟩ := space.move out.frame
  have pos : v.pc = codeBase l + 236 := out.parsed.pc.trans (by cases l <;> rfl)
  have save := write pos valid
  refine ⟨v,?_,out,valid⟩
  refine path.bind (b' := 0) (o' := 32) ?_
  intro t eq
  subst t
  exact .steps save (FixedSegment.next (post := fun u => u = pending l v)
    (s := pending l v) rfl)
end

end Alias29.U2752.OwnerMatched.Meter
