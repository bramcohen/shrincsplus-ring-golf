import SignLogCapIssueKey2752
import SignLogUntilPrefix2752
import SignEntry2752

/-! Apply the machine prefix at zero remaining fuel. See SignLogCapIssue2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog.History (im)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open KeygenPath (selfRunUntil)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {s t : MachineState} {h : Hash} {stop : MachineState → Prop} {n : ℕ}

theorem arrived_prefix (path : Prefix im h stop s t n) : Arrived s h t := by
  have eq : (evalWithAnswerFn h (selfRunUntil im stop n s)).1 = t := by
    have e := congrArg Prod.fst (path 0)
    rw [Nat.zero_add] at e
    exact e
  rw [← eq]
  exact stopped im h stop n s

theorem top_miss {sk : SecretKey} {m : Message}
    (path : Prefix im h stop (Signer.Entry.treeState (initialState sub .sign (sk,m))) t n)
    (pc : t.pc = 0x1010) (bad : t.getReg .x10 = 0) :
    TopMiss (initialState sub .sign (sk,m)) h := by
  have placed : CodeAt im 0x1000 Signer.Entry.callCode :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  let z := initialState sub .sign (sk,m)
  have start : z.pc = 0x1000 := initialState_pc _ _ _
  have run : Steps im z 4 4 (Signer.Entry.treeState z) :=
    symRun_sound Signer.Entry.setup placed z start True.intro
  exact ⟨t,Issued.Path.steps run (arrived_prefix path),pc,bad⟩

#print axioms arrived_prefix
#print axioms top_miss
end Alias29.U2752.SignerLog.CapIssue
