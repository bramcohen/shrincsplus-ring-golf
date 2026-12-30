import SignLogCapPairWalk2752
import OwnerMatched2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
open TargetStages.Issue (Prefix TracePrefix ownerStop)
open TopSeek (loc)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open TopHash (pairState pairWords PairReady)
open OwnerMatched (at_entry request)
open TopTwins (charge endWord)
variable {l : Tree} {s t u : MachineState} {n m : Nat} {h : Hash}

def codeBase (l : Tree) := OwnerMatched.origin l.seek 90

theorem site (l : Tree) : OwnerMatched.Site l.seek 90 := by
  apply OwnerMatched.Site.owner
  cases l
  · exact .four
  · exact .five
  · exact .six

theorem charge_le' (x : Word) : charge x ≤ 6 := by
  unfold charge
  split_ifs <;> decide

def headBlocks (l : Tree) : Walk.Blocks :=
  [(loc (l.seek) 90,(OwnerMatched.code 90).take 42)]

def tailBlocks (l : Tree) : Walk.Blocks :=
  [(loc (l.seek) (90 + 43),(OwnerMatched.code 90).drop 43),
   (l.seek,(TopSeek.ownerCode).take 38)]

theorem head_code (l : Tree) :
    CodeAt image (loc (l.seek) 90) ((OwnerMatched.code 90).take 42) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem head_old (l : Tree) : Walk.Placed Signer.image (headBlocks l) := by
  cases l <;> refine ⟨?_,trivial⟩ <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem head_new (l : Tree) : Walk.Placed image (headBlocks l) := ⟨head_code l,trivial⟩

theorem tail_old (l : Tree) : Walk.Placed Signer.image (tailBlocks l) := by
  cases l <;> refine ⟨?_,?_,trivial⟩ <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem tail_new (l : Tree) : Walk.Placed image (tailBlocks l) := by
  cases l <;> refine ⟨?_,?_,trivial⟩ <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem pair_prep' (pc : s.pc = loc (l.seek) 90) (ready : PairReady s) :
    Quiet image ownerStop s (pairState s (codeBase l)) 13 := by
  have go : ¬ ownerStop s := by unfold ownerStop; rw [pc]; cases l <;> decide
  have op : fetch image s = some (.base (.BEQ .x4 .x6 576)) :=
    (CodeAt.fetch_at (head_code l) 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)).trans rfl
  have here : s.pc = codeBase l + 136 := pc.trans at_entry.symm
  have step : ordinaryStep s (.base (.BEQ .x4 .x6 576)) = some (s.setPC (codeBase l+140)) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,here,
      BitVec.add_assoc,beq_false_of_ne ready.nonroot,Bool.false_eq_true,if_false]
    rfl
  have run := symRun_reloc TopHash.pair rfl (site l).pair.prepare (s.setPC (codeBase l+140))
    rfl ((Oblig.all_setPC s _ _).mpr ready.valid)
  rw [bv_reloc_off _ _ _ 188 (by simp [TopHash.pair.res,E.eval]),SymState.toState_setPC_base] at run
  have ok : OwnerWalk.test (headBlocks l) 12 (s.setPC (codeBase l+140)).pc := by
    change OwnerWalk.test (headBlocks l) 12 (codeBase l+140)
    cases l <;> decide +kernel
  exact .step go op step (OwnerWalk.transfer (head_old l) (head_new l) ok run le_rfl).2

theorem pair_call' (h : Hash) (pc : s.pc = loc (l.seek) 90) (ready : PairReady s) :
    let u := writeHash (pairState s (codeBase l)) (h (request s))
    Prefix image h ownerStop s u 14 ∧ TracePrefix h ownerStop s u 14 [request s] := by
  have prep := (pair_prep' pc ready).sound h
  have call := ready.call_shared (site l).pair (pc.trans at_entry.symm)
  have op : fetch image (pairState s (codeBase l)) = some (.base .ECALL) := by
    refine (CodeAt.fetch_at (head_code l) 13 0x73 rfl _ ?_).trans rfl
    change codeBase l + 188 = _
    rw [← at_entry,BitVec.add_assoc]
    rfl
  have go : ¬ ownerStop (pairState s (codeBase l)) := by
    have pos : (pairState s (codeBase l)).pc = codeBase l + 188 := rfl
    unfold ownerStop
    rw [pos]
    cases l <;> decide
  have ask := Prefix.hash (h := h) go op call.ports.mode call.valid
  have trace := TracePrefix.hash (h := h) go op call.ports.mode call.valid
  have input : hashInput (pairState s (codeBase l)) = request s := call.input
  rw [input] at ask trace
  exact ⟨prep.1.trans ask,prep.2.trans trace⟩

end Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
