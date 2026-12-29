import SignLogIssue2752
import SignLogCapFailurePrefix2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.SignRows (Stages)
open Uniform2752.Digest (Place)
open Uniform2754.Calls.Digest (Stage)
open Alias29.U2752.Signer.Scan.SavedPath (region)
open Issue (treeRun haltRun tree_link halt_link)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

def runPrefix (h : Hash) (s : MachineState) (f : Stage) : MachineState × ℕ :=
  let x := treeRun h s .ht2
  let y := treeRun h x.1 .ht1
  let z := treeRun h y.1 .ht0
  match f with
  | .third => (x.1,x.2.steps)
  | .second => (y.1,x.2.steps + y.2.steps)
  | .first => (z.1,x.2.steps + y.2.steps + z.2.steps)
  | .owner => Issue.chain h s

theorem link (h : Hash) (s : MachineState) (f : Stage) :
    ExitLink image h s (runPrefix h s f).1 (runPrefix h s f).2 := by
  cases f with
  | third => exact tree_link h s .ht2
  | second => exact (tree_link h s .ht2).trans (tree_link h _ .ht1)
  | first => exact ((tree_link h s .ht2).trans (tree_link h _ .ht1)).trans (tree_link h _ .ht0)
  | owner => exact Issue.chain_link h s

def Ends (h : Hash) (s : MachineState) (b : ℕ) (f : Stage) : Prop :=
  let z := runPrefix h s f
  z.2 + 45 ≤ b ∧ z.1.pc = failurePC f ∧ RetryFrame s z.1 ∧
    ∀ q, region q → z.1.getMem q = s.getMem q

structure Agreement (h : Hash) (s : MachineState) (T : Stages ℕ Unit)
    (p : Place) (b : ℕ) : Prop where
  third : (T.r3 h p).2.1 ≠ true → Ends h s b .third
  second : (T.r3 h p).2.1 = true → (T.r2 h p).2.1 ≠ true → Ends h s b .second
  first : (T.r3 h p).2.1 = true → (T.r2 h p).2.1 = true →
    (T.r1 h p).2.1 ≠ true → Ends h s b .first
  owner : (T.r3 h p).2.1 = true → (T.r2 h p).2.1 = true →
    (T.r1 h p).2.1 = true → (T.r0 h p).2 = none → Ends h s b .owner

theorem Agreement.failure {h : Hash} {s : MachineState} {T : Stages ℕ Unit}
    {p : Place} {b : ℕ} {f : Stage} (a : Agreement h s T p b)
    (bad : T.outcome h p = Sum.inl f) : FailurePrefix h s f b := by
  refine ⟨_,_,link h s f,?_⟩
  change Ends h s b f
  unfold Stages.outcome at bad
  split at bad
  next h3 =>
    split at bad
    next h2 =>
      split at bad
      next h1 =>
        split at bad
        · contradiction
        next h0 => cases bad; exact a.owner h3 h2 h1 h0
      next h1 => cases bad; exact a.first h3 h2 h1
    next h2 => cases bad; exact a.second h3 h2
  next h3 => cases bad; exact a.third h3

end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
