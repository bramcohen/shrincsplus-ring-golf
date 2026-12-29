import SignLogIssueStages2752
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base (ExecCost)
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.KeygenPath (queryTrace)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Uniform2752.SignRows (AddressStages Stages Within)
open Uniform2752.Digest (Place)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

variable {h : Hash} {v w z : MachineState} {p : Place} {r : Salt} {a : BitVec 256}
  {b b3 b2 b1 b0 : ℕ}

theorem issue_only (middle bottom near : Ready)
    (third : Pass h v w .ht2 0 (0,0,0,p.2.2.2) (0,0,p.2.2) middle b3)
    (second : ∀ t s, middle t s → Pass h v s .ht1 t (0,0,p.2.2) (0,p.2) bottom b2)
    (first : ∀ t s, bottom t s → Pass h v s .ht0 t (0,p.2) p near b1)
    (last : ∀ t s, near t s → (evalWithAnswerFn h (owner v r a p t)).2 = some () →
      Succeeds image h s b0)
    (limit : b3 + b2 + b1 + b0 ≤ b)
    (yes : ((program v).S r a).outcome h p = .inr ()) : Succeeds image h w b := by
  let T := (program v).S r a
  obtain ⟨h3,h2,h1,ok⟩ := flags T yes
  let x := treeRun h w .ht2
  let y := treeRun h x.1 .ht1
  let z := treeRun h y.1 .ht0
  have e3 : middle (T.r3 h p).2.2 x.1 ∧ x.2.steps ≤ b3 :=
    Pass.transfer (v := v) (h := h) (w := w) (fun c => (0,0,c,p.2.2.2)) 0 p.2.2.1 .ht2 0 third h3
  have e2 : bottom (T.r2 h p).2.2 y.1 ∧ y.2.steps ≤ b2 :=
    Pass.transfer (v := v) (h := h) (w := x.1) (fun d => (0,d,p.2.2)) 0 p.2.1 .ht1 (T.r3 h p).2.2 (second _ _ e3.1) h2
  have e1 : near (T.r1 h p).2.2 z.1 ∧ z.2.steps ≤ b1 :=
    Pass.transfer (v := v) (h := h) (w := y.1) (fun i => (i,p.2)) 0 p.1 .ht0 (T.r2 h p).2.2 (first _ _ e2.1) h1
  have done := last _ _ e1.1 ok
  have path := ((tree_link h w .ht2).trans (tree_link h x.1 .ht1)).trans (tree_link h y.1 .ht0)
  exact path.success done
    (le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add e3.2 e2.2) e1.2) le_rfl) limit)

end
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue
