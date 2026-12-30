import SignLogA5ReachMiss2752
import SignLogCapIssueStart2752
import SignLogCapIssueHalt2752

/-! First-return selection and the remaining S11 inputs. See A5Reach2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.FieldTree (Node)
open Signer.TopTokens (mark)
open Signer.Scan (Paying)
open SignerLog.Scan.TargetStages (Reached program S)
open SignerLog.Scan.TargetStages.Retry.A5 (ScanB)
open SignerLog.CapIssue (atScan)
open Uniform2752.GiveUp.Phys (selectPhys)
open Uniform2752.Digest (Place)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {sk : SecretKey} {m : Message} {h : Hash} {p : Node × Node}
    {tree s t : MachineState} {fs : History Place} {i j : ℕ}

theorem AtReturn.reached (d : AtReturn sk m h p tree)
    (scan : ScanB (tailEntry sk m) tree h (mark p) fs i j s) (q : Place)
    (sel : selectPhys (mark p) fs (answer (tailEntry sk m) h i) = some q)
    (pay : Paying s t i (answer (tailEntry sk m) h i) q) :
    let salt := saltAt (tailEntry sk m) h i
    let a := answer (tailEntry sk m) h i
    let T := (program (atScan (tailEntry sk m) h)).S salt a
    Reached h T q ∧ (S sk m salt a).outcome h q = T.outcome h q := by
  have ok := (d.select fs i j s scan q t sel pay).1
  exact ⟨ok,d.start.result ok⟩

theorem scanLimit (d : ScanAt (tailEntry sk m) tree h (mark p) fs i j s) :
    j < 15 ∧ i < 2^25 - 2^21*j ∧ s.getReg .x26 = BitVec.ofNat 64 (2^25 - 2^21*j) := by
  obtain ⟨a,b⟩ := d.live
  exact ⟨a,by omega,d.bound⟩

theorem AtReturn.retryWord (d : AtReturn sk m h p tree)
    (scan : ScanAt (tailEntry sk m) tree h (mark p) fs i j s) (paid : 0 < j) :
    s.getMem 0x18d8 ≠ (atScan (tailEntry sk m) h).getMem 0x18d8 := by
  intro eq
  have amount := scan.paid
  rw [eq,d.scan.1.paid] at amount
  omega

#print axioms AtReturn.reached
#print axioms scanLimit
#print axioms AtReturn.retryWord
end Alias29.U2752.LogCap

namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.LogCap
open Signer.TopTokens (mark)
open SignerLog.Scan.TargetStages (tailLoaded)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

def Continuations (sk : SecretKey) (m : Message) (h : Hash) (p : Node × Node)
    (tree : MachineState) : Prop :=
  let z := tailEntry sk m
  let top : Top := fun t a => t = tree ∧ a = mark p
  RowSupply z h top ∧ PaidHalt z h m (packetKey h p) top

theorem visitsCap {sk : SecretKey} {m : Message} {h : Hash} {p : Node × Node}
    {tree : MachineState} (supply : Continuations sk m h p tree) :
    Paid (tailEntry sk m) h m (packetKey h p) (fun t a => t = tree ∧ a = mark p) :=
  paid_rows supply.1 (supply.2.finalOutput (tailLoaded sk m))

theorem issue_from_return {b : Keygen.Budget}
    (run : ∀ sk, Keygen.Local sub b KeygenTie.plan sk) (fits : b.bound < CYCLE_LIMIT)
    (provide : ∀ sk m h p, evalWithAnswerFn h (Alias29.U2752.Top.root Alias29.U2752.Top.scanFull sk) = some p →
      ∀ tree, AtReturn sk m h p tree → Continuations sk m h p tree) : Statement := by
  refine issue_key_rows run fits BootProof.actualMiss ?_
  intro sk m h p pair
  obtain ⟨tree,d⟩ := actualReturn sk m h p pair
  obtain ⟨rows,halt⟩ := provide sk m h p pair tree d
  exact ⟨tree,⟨[],d.scan.1⟩,rows,halt.finalOutput (tailLoaded sk m)⟩

#print axioms visitsCap
#print axioms issue_from_return
end Alias29.U2752.SignerLog.CapIssue
