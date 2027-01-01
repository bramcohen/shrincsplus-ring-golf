import SignLogCapPairHead2752
import SignLogCapWalkLeg2752

/-! Charge the installed preparation and request from SignLogCapPairHead2752.
See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
open LogCap.OwnerWalk (Leg)
open TopSeek (loc)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open TopHash (pairState pairWords PairReady)
open OwnerMatched (at_entry request)
open TopTwins (charge endWord)
variable {l : Tree} {s t u : MachineState} {n m : Nat} {h : Hash}

theorem paidPrep (pc : s.pc = loc (l.seek) 90) (ready : PairReady s) :
    Steps image s 13 13 (pairState s (codeBase l)) := by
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
  exact Steps.step op step (OwnerWalk.transfer (head_old l) (head_new l) ok run le_rfl).1


theorem paidCall (q : Hash) (pc : s.pc = loc (l.seek) 90) (ready : PairReady s) :
    Leg q s (writeHash (pairState s (codeBase l)) (q (request s))) 1 13 := by
  have run := paidPrep pc ready
  have call := ready.call_shared (site l).pair (pc.trans at_entry.symm)
  have op : fetch image (pairState s (codeBase l)) = some (.base .ECALL) := by
    refine (CodeAt.fetch_at (head_code l) 13 0x73 rfl _ ?_).trans rfl
    change codeBase l + 188 = _
    rw [← at_entry,BitVec.add_assoc]
    rfl

  have input : hashInput (pairState s (codeBase l)) = request s := call.input
  have one : (hashInput (pairState s (codeBase l))).blocks = 1 := by rw [input]; rfl
  have ask := Leg.request q op call.ports.mode call.valid one
  rw [input] at ask
  exact (Leg.steps q run).trans ask

#print axioms paidCall
end Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
