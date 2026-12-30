import SignLogS11Miss2752
import Top2752KeygenTieFull

/-! Generated keys and the two possible top scan outcomes. See S11Outer2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.LogCap
open Signer.IssueWire (wire accepts)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

theorem statementOfReturned
    (found : ∀ {sk : SecretKey} {m : Message} {h : Hash} {p : Node × Node} {tree : MachineState},
      BootProof.Returned sk m h p tree →
      evalWithAnswerFn h (Top.root Top.scanFull sk) = some p →
      Issued.Signing sub wire h sk m (Issued.SplitSalt.ask m)
        (accepts h m (packetKey h p)) (2^25) 15) : Statement := by
  intro h sk m pk key
  cases pair : evalWithAnswerFn h (Top.root Top.scanFull sk) with
  | none =>
    have boot : Boot (initialState sub .sign (sk,m)) h (fun _ _ => False) :=
      .inl (BootProof.outerMiss sk m h pair)
    apply signing (top := fun _ _ => False) boot.path
    intro n hn k hk tree a fs s bad
    exact False.elim bad
  | some p =>
    obtain ⟨tree,ret⟩ := (BootProof.topAgreement sk m h p pair).returned
    have run : Keygen.Local sub (KeygenTie.budgetOf (KeygenTie.tie sk)) KeygenTie.plan sk :=
      KeygenTie.path_of_tie_at (KeygenTie.tie sk) rfl (KeygenTie.tie_hm sk)
    rw [pair_key run (KeygenTie.tie_fits sk) key pair]
    exact found ret pair

#print axioms statementOfReturned
end Alias29.U2752.SignerLog.CapIssue
