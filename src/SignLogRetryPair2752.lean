import SignLogRetryStages2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Uniform2752.Digest (Place)
open Issue (Ready haltRun)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {h : Hash} {v w : MachineState} {p : Place} {r : Salt} {a : BitVec 256}
    {b b3 b2 b1 b0 : ℕ}

theorem Compare.issue {l : Layer} {t : ℕ} {base : Place} {next : Ready}
    (d : Compare h v w l t base p next b) : Issue.Pass h v w l t base p next b := by
  intro hit
  obtain ⟨cover,⟨ready,_⟩,cost⟩ := d.pass hit
  exact ⟨cover,ready,cost⟩

theorem both (middle bottom near : Ready)
    (third : Compare h v w .ht2 0 (0,0,0,p.2.2.2) (0,0,p.2.2) middle b3)
    (second : ∀ t s, middle t s → Compare h v s .ht1 t (0,0,p.2.2) (0,p.2) bottom b2)
    (first : ∀ t s, bottom t s → Compare h v s .ht0 t (0,p.2) p near b1)
    (last : ∀ t s, near t s →
      (Issue.Finish (haltRun h s).1 (haltRun h (ownerStart v r a p t)).1 ∧
        (haltRun h s).2.steps ≤ b0) ∧
      ((evalWithAnswerFn h (owner v r a p t)).2 = none →
        Miss s (haltRun h s).1 .owner (haltRun h s).2.steps b0))
    (limit : b3 + b2 + b1 + b0 + 45 ≤ b) :
    Issue.Agreement h w v r a p b ∧ Agreement h w ((program v).S r a) p b :=
  ⟨Issue.agreement middle bottom near third.issue
      (fun t s ready => (second t s ready).issue)
      (fun t s ready => (first t s ready).issue)
      (fun t s ready => (last t s ready).1) (by omega),
    agreement middle bottom near third second first
      (fun t s ready => (last t s ready).2) limit⟩

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
