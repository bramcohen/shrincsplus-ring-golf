import SignLogPair2752
import OwnerMatched2752

/-! See docs/reduction/SignLogNonroot2752.md. -/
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

open TopSeek (loc)
open Tip (matched codeBase)
open TopHash (pairState pairWords PairReady)
open OwnerMatched (at_entry request)
open TopTwins (charge endWord)
variable {l : Layer} {s t u : MachineState} {n m : Nat} {h : Hash}

def nonrootBlocks (l : Layer) : Walk.Blocks :=
  (loc (seekPC l) (matched l),OwnerMatched.code (matched l)) :: seekBlocks l

theorem old_blocks (l : Layer) : Walk.Placed Signer.image (nonrootBlocks l) :=
  ⟨(Tip.site l).image,old_seek l⟩

theorem new_block (l : Layer) :
    CodeAt image (loc (seekPC l) (matched l)) (OwnerMatched.code (matched l)) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem new_blocks (l : Layer) : Walk.Placed image (nonrootBlocks l) :=
  ⟨new_block l,LogHeap.Seek.installed l,trivial⟩

theorem pair_prep (pc : s.pc = loc (seekPC l) (matched l)) (ready : PairReady s) :
    Quiet image (stop l) s (pairState s (codeBase l)) 13 := by
  have go : ¬ stop l s := by unfold stop; rw [pc]; cases l <;> decide
  have op : fetch image s = some (.base (.BEQ .x4 .x6 576)) :=
    (CodeAt.fetch_at (new_block l) 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)).trans rfl
  have here : s.pc = codeBase l + 136 := pc.trans at_entry.symm
  have step : ordinaryStep s (.base (.BEQ .x4 .x6 576)) = some (s.setPC (codeBase l+140)) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,here,
      BitVec.add_assoc,beq_false_of_ne ready.nonroot,Bool.false_eq_true,if_false]
    rfl
  have run := symRun_reloc TopHash.pair rfl (Tip.site l).pair.prepare (s.setPC (codeBase l+140))
    rfl ((Oblig.all_setPC s _ _).mpr ready.valid)
  rw [bv_reloc_off _ _ _ 188 (by simp [TopHash.pair.res,E.eval]),SymState.toState_setPC_base] at run
  have ok : Walk.test (nonrootBlocks l) 12 (s.setPC (codeBase l+140)).pc := by
    change Walk.test (nonrootBlocks l) 12 (codeBase l+140)
    cases l <;> decide +kernel
  exact .step go op step (Walk.transfer l (old_blocks l) (new_blocks l) ok run le_rfl).2

theorem pair_call (h : Hash) (pc : s.pc = loc (seekPC l) (matched l)) (ready : PairReady s) :
    let u := writeHash (pairState s (codeBase l)) (h (request s))
    Prefix image h (stop l) s u 14 ∧ TracePrefix h (stop l) s u 14 [request s] := by
  have prep := (pair_prep pc ready).sound h
  have call := ready.call_shared (Tip.site l).pair (pc.trans at_entry.symm)
  have op : fetch image (pairState s (codeBase l)) = some (.base .ECALL) := by
    refine (CodeAt.fetch_at (new_block l) 13 0x73 rfl _ ?_).trans rfl
    change codeBase l + 188 = _
    rw [← at_entry,BitVec.add_assoc]
    rfl
  have go : ¬ stop l (pairState s (codeBase l)) := by
    have pos : (pairState s (codeBase l)).pc = codeBase l + 188 := rfl
    unfold stop
    rw [pos]
    cases l <;> decide
  have ask := Prefix.hash (h := h) go op call.ports.mode call.valid
  have trace := TracePrefix.hash (h := h) go op call.ports.mode call.valid
  have input : hashInput (pairState s (codeBase l)) = request s := call.input
  rw [input] at ask trace
  exact ⟨prep.1.trans ask,prep.2.trans trace⟩

end Alias29.U2752.SignerLog.Scan.PathWindow
